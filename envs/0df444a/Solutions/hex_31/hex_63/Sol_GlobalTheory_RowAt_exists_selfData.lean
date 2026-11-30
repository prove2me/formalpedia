-- Prove2me | solution 1 for GlobalTheory.RowAt.exists_selfData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:53:05.653373+00:00
-- url     : https://prove2.me/submissions/f81a011a-e5a7-409c-960c-55e35bd3b36e

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_00.hex_3c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieTop
import Definitions.hex_3b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsMatrixStandardToHyperbolicInertPlaceStatement
import Definitions.hex_69.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmEmbeddingsIntegralAndDistinctModMaximalStatement
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIdempotentFrobeniusOrbitUnramifiedStatement
import Definitions.hex_85.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SeparatedEmbeddingsDirectionsTypedBasisStatement
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSelfConjugatePlaceDataIntChart
import Theorems.hex_34.hex_b1.Thm_GlobalTheory_RowAt_sum_sigma_extend
import Theorems.hex_f6.hex_d2.Thm_GlobalTheory_RowAt_card_sigma_fst_add
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_37.hex_62.Thm_Formalism_L2_FormalSeriesBounds_embedding_conjugate
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_d9.hex_4d.Thm_GlobalTheory_T_cmEmbeddings_integral_and_distinct_mod_maximal
import Theorems.hex_4e.hex_9d.Thm_GlobalTheory_T_exists_idempotent_frobeniusOrbit_unramified
import Theorems.hex_78.hex_1a.Thm_GlobalTheory_T_exists_matrix_standard_to_hyperbolic_inertPlace
import Theorems.hex_90.hex_83.Thm_GlobalTheory_T_separatedEmbeddings_directions_typedBasis
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowAt
namespace GlobalTheory.RowAt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (lv : Level H) (Xo : Moduli Dw lv) (c : Coeff lv) [StarRing (𝓞 E)], (∀ x : 𝓞 E, star x = H.bar x) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C3 : IntChart T io y) (C : Type) [Field C] [CharZero C] (V : VF C) (ι : T.Fr →+* C), EmbOK T V ι → ∀ (k : ℕ) (Y : FBChart C V (𝓞 E) (chD C3.ch)), IsBC C3 ι k Y → ∀ (Orb : Type) [Fintype Orb] (lab : LabS E Orb), ArithS V io ι lab → ∃ p : ∀ o, SelfData Y 2 (lab.II Dw o), IsSelfOf C3 ι Y lab p ∧ SelfSep Y p ∧ (lab.RankOK Dw → ∀ o, (Y.rawSelf (p o)).RankHyp ∧ (Y.rawSelf (p o)).AltC) := by
  intro E _ _ _ H Dw lv Xo c _ hstar T io y C3 C _ _ V ι hι k Y hY Orb _ lab ha
  obtain ⟨hint, hsep⟩ := GlobalTheory.T.cmEmbeddings_integral_and_distinct_mod_maximal E H lv c T io C V ι hι ha.unr
  have hsep' : ∀ x x' : Orb × ZMod 2, x ≠ x' →
      ∃ a : 𝓞 E, V.v (emA3 io ι (lab.tau x.1 x.2) a - emA3 io ι (lab.tau x'.1 x'.2) a) = 0 :=
    fun x x' h => hsep _ _ fun e => h (ha.inj e)
  have hsep1 : ∀ o (s s' : ZMod 2), s ≠ s' →
      ∃ a : 𝓞 E, V.v (emA3 io ι (lab.tau o s) a - emA3 io ι (lab.tau o s') a) = 0 :=
    fun o s s' h => hsep' (o, s) (o, s') fun e => h (Prod.mk.inj e).2
  have hconj : ∀ o (a : ZMod 2) (x : 𝓞 E), emA3 io ι (lab.tau o a) (star x) = emA3 io ι (lab.tau o (a + 1)) x := by
    intro o a x
    rw [ha.conj o a, embedding_conjugate hstar]
  have hgeo := fun o => GlobalTheory.T.separatedEmbeddings_directions_typedBasis E H Dw lv Xo c hstar T io y C3 C V ι hι k Y hY (ZMod 2) (lab.tau o) (hsep1 o)
  have := Y.algClosed
  have hgm := fun o => GlobalTheory.T.exists_matrix_standard_to_hyperbolic_inertPlace C V Y.l_odd Y.cpl (𝓞 E) (fun a => emA3 io ι (lab.tau o a))
    (fun a x => hint _ x) (ha.frob o) (hsep1 o 0 1 (by decide)) (hconj o)
  choose gm hlim hhyp using hgm
  let p : ∀ o, SelfData Y 2 (lab.II Dw o) := fun o =>
    { em := fun a => emA3 io ι (lab.tau o a)
      em_int := fun a x => hint _ x
      em_frob := ha.frob o
      em_sep := hsep1 o
      em_unr := GlobalTheory.T.exists_idempotent_frobeniusOrbit_unramified E H lv c T io C V ι hι ha.unr 2 (lab.tau o) (ha.frob o)
      hd := 1
      hd_ne := by decide
      hd_two := by decide
      em_conj := hconj o
      e := fun x i => ι (chartUnitVectors C3 ⟨lab.tau o x.1, x.2⟩ i)
      ty0 := fun x => x.1
      e_int := fun x i => (hgeo o).1 x.1 x.2 i
      e_eig := fun x a => (hgeo o).2.1 x.1 x.2 a
      e_sat := by
        obtain ⟨w, h1, h2⟩ := (hgeo o).2.2.1
        exact ⟨w, h1, fun q q' => by convert h2 q q'⟩
      e_full := fun a v hv => by
        obtain ⟨b, hb⟩ := (hgeo o).2.2.2 a v hv
        obtain ⟨b', h1, h2⟩ := sum_sigma_extend (fun s => Dw.mult (lab.tau o s))
          (fun (x : lab.II Dw o) i => ι (chartUnitVectors C3 ⟨lab.tau o x.1, x.2⟩ i)) a b
        exact ⟨b', h1, hb.trans h2⟩
      gm := gm o
      gm_lim := hlim o
      gm_hyp := hhyp o
      n := lab.n
      j := lab.j
      j' := lab.j'
      big := fun g s => s = ((g.val : ℕ) : ZMod 2) }
  refine ⟨p, ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ _ _ => Iff.rfl⟩, hsep', fun hr o => ⟨⟨?_, ?_, ?_⟩, by decide, ?_⟩⟩
  · show ∀ (g : Fin 2) (a : ZMod 2), a = (((1 - g).val : ℕ) : ZMod 2) ↔ ¬ a = ((g.val : ℕ) : ZMod 2)
    decide
  · intro g a hb
    change a = ((g.val : ℕ) : ZMod 2) at hb
    subst hb
    fin_cases g
    · exact (card_sigma_fst (fun a => Dw.mult (lab.tau o a)) _).trans (hr o).1
    · exact (card_sigma_fst_add (fun a => Dw.mult (lab.tau o a)) 1 _).trans (hr o).1
  · intro g a hb
    change ¬ a = ((g.val : ℕ) : ZMod 2) at hb
    fin_cases g
    · obtain rfl : a = 1 := by revert hb; revert a; decide
      exact (card_sigma_fst (fun a => Dw.mult (lab.tau o a)) _).trans (hr o).2
    · obtain rfl : a = 0 := by revert hb; revert a; decide
      exact (card_sigma_fst_add (fun a => Dw.mult (lab.tau o a)) 1 _).trans (hr o).2
  · show ∀ a : ZMod 2, a = (((0 : Fin 2).val : ℕ) : ZMod 2) ↔ Even a.val
    decide
end GlobalTheory.RowAt
