-- Prove2me | Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicValueIntegrality
-- name    : Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicValueIntegrality
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T12:54:19.881371+00:00
-- url     : https://prove2.me/theorems/0793c841-bce4-5fd1-9d74-885abd1acbc4
-- title:
--   Harmonic Value Integrality
-- statement:
--   Definitions and structural lemmas for Harmonic Value Integrality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/HarmonicValueIntegrality.lean

import Mathlib
import Definitions.hex_4f.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramifiedOfCharts
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.HarmonicValueIntegrality
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
section Poly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
def IsIntHarm (Dw : Datum H) (T : CDVR) (n : ℕ) (P : MvPolynomial (LtN Dw n) T.Fr) : Prop :=
  (∀ m, P.coeff m ∈ (algebraMap T.V T.Fr).range) ∧
    ∀ (τ : E →+* ℂ) (i : Fin (Dw.mult τ)) (i' : Fin (Dw.mult (ComplexEmbedding.conjugate τ))),
      InPsi H τ →
        ∑ b : Fin n, MvPolynomial.pderiv (⟨τ, i, b⟩ : LtN Dw n)
          (MvPolynomial.pderiv (⟨ComplexEmbedding.conjugate τ, i', b⟩ : LtN Dw n) P) = 0
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
def chartVal {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io} (C : IntegralChartA3 Xo c T io y) (k : ℕ) {n : ℕ}
    (P : MvPolynomial (LtN Dw n) T.Fr) (f : PS T.Fr n (chD C.ch)) : T.Fr :=
  letI := io.toAlgebra
  nabValN C.ch.B T.Fr C.ch.h H.w0 k f (fun ℓ : LtN Dw n => ℓ.2.2) (fun ℓ => C.ch.uvec ⟨ℓ.1, ℓ.2.1⟩) P
omit [StarRing (𝓞 E)] in

theorem isIntHarm_of_mem_FFV (T : CDVR) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (P : MvPolynomial (LtN Dw n) T.Fr)
    (hP : P ∈ FFV (Dw := Dw) T a n) : IsIntHarm Dw T n P := by
  refine ⟨hP.2, fun τ i i' hτ => ?_⟩
  have h := hP.1.1
  simp only [harmK, Submodule.mem_iInf, LinearMap.mem_ker] at h
  have h1 := h τ hτ i i'
  simpa [lap, Matrix.one_apply, LinearMap.sum_apply] using h1
omit [StarRing (𝓞 E)] in

example (T : CDVR) (n : ℕ) (ℓ : LtN Dw n) : IsIntHarm Dw T n (MvPolynomial.X ℓ) := by
  classical
  refine ⟨fun m => ?_, fun τ i i' _ => ?_⟩
  · rw [MvPolynomial.coeff_X]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs <;> simp
end Poly
def HarmonicValueIntegral : Prop :=
  ∀ (D : D7) (T : Top D) (_h : LawsP T) (j : ℕ) (_hj : InR D j) [StarRing (𝓞 D.host.E)],
    (∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a) →
    ∀ (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (y : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
      (la : HeightOneSpectrum (𝓞 T.Q.c.F)), OverLa la Tc.V io e → y.IsAlg →
      (∀ p ∈ (D.host.small ∪ {D.host.q, D.host.d, D.host.g 0, D.host.g 1} : Finset ℕ), (p : 𝓞 T.Q.c.F) ∉ la.asIdeal) →
      ∀ (C : IntegralChartA3 (T.Q.Xo j) T.Q.c Tc io y) (k n : ℕ)
        (P : MvPolynomial (LtN (T.Q.Dw j) n) Tc.Fr), IsIntHarm (T.Q.Dw j) Tc n P →
        ∀ f : PS Tc.Fr n (chD C.ch), IsIntPS Tc f → 0 ≤ nval Tc.V e (chartVal C k P f)
example (hS : HarmonicValueIntegral) (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j)
    [StarRing (𝓞 D.host.E)] (hst : ∀ a : 𝓞 D.host.E, star a = T.Q.H.bar a)
    (Tc : CDVR) (io : T.Q.c.F →+* Tc.Fr) (y : IntFr (T.Q.Xo j) T.Q.c Tc io) (e : ℕ)
    (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (ho : OverLa la Tc.V io e) (hy : y.IsAlg)
    (hp : ∀ p ∈ (D.host.small ∪ {D.host.q, D.host.d, D.host.g 0, D.host.g 1} : Finset ℕ), (p : 𝓞 T.Q.c.F) ∉ la.asIdeal)
    (C : IntegralChartA3 (T.Q.Xo j) T.Q.c Tc io y) (k n : ℕ) (a : (D.host.E →+* ℂ) × ℕ → ℕ) :
    0 ≤ nuLocC C e k a n :=
  le_iInf fun P => le_iInf fun hP => le_iInf fun f => le_iInf fun hf =>
    hS D T h j hj hst Tc io y e la ho hy hp C k n P (isIntHarm_of_mem_FFV Tc a n P hP) f hf
end GlobalTheory.IndefiniteRowSideFullHecke.HarmonicValueIntegrality


