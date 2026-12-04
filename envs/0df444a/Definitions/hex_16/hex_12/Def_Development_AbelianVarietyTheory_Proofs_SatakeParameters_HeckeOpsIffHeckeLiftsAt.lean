-- Prove2me | Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:46:08.686368+00:00
-- url     : https://prove2.me/theorems/16120b52-05d7-5159-aaec-b747ab3717f1
-- title:
--   Hecke Ops Iff Hecke Lifts At
-- statement:
--   Definitions and structural lemmas for Hecke Ops Iff Hecke Lifts At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeOpsIffHeckeLiftsAt.lean

import Mathlib
import Definitions.hex_33.hex_05.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalTransferIntertwiners
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_LocalizationParts
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_7f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallExistsTransfer
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Theorems.hex_9c.hex_fb.Thm_Formalism_DivisionValues_GluingInclusion_conjIdeal_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_IdemSupport_delta_unique
import Theorems.hex_8a.hex_ff.Thm_GlobalTheory_IdemSupport_eq_or_eq_cP
import Theorems.hex_68.hex_b0.Thm_GlobalTheory_IdemSupport_exists_comp
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_d0.hex_00.Thm_GlobalTheory_IdemSupport_isConjPl_iff
import Theorems.hex_f0.hex_8d.Thm_GlobalTheory_IdemSupport_placeIdem_unique
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_IdemSupport_place_comp
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_IdemSupport_place_idem
import Theorems.hex_eb.hex_ad.Thm_GlobalTheory_IdemSupport_tie_iff
import Theorems.hex_1f.hex_4f.Thm_GlobalTheory_SplitHeckeAdj_eq_conj_of_isConjPl
import Theorems.hex_78.hex_d7.Thm_GlobalTheory_SplitHeckeAdj_isConjPl_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
namespace GlobalTheory.HeckeLiftsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section General
end General
variable {D : D7}
theorem isInertPl_iff (P : Pl D.host.E) : IndefiniteRowSideFullHecke.InertSphericalIndices.IsInertPl P ↔ IsConjPl P P := by
  unfold IndefiniteRowSideFullHecke.InertSphericalIndices.IsInertPl
  rw [Formalism.DivisionValues.GluingInclusion.conjIdeal_eq]
  constructor
  · intro h
    have := SplitHeckeAdj.isConjPl_conj P
    rwa [HeightOneSpectrum.ext h] at this
  · intro h
    rw [← SplitHeckeAdj.eq_conj_of_isConjPl h]
theorem exists_idem {P : Pl D.host.E} (hP : IsConjPl P P) :
    ∃ e : Formalism.L2.Theta.AE D, IsPrimeIdem P e e ∧ (∀ f, Formalism.L2.JoinChr.IsPlIdem D f P ↔ f = e) ∧
      ∀ f, (∃ ε, IsPlaceIdem D (P.under (𝓞 D.host.F)) ε ∧ f = algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) ε) ↔ f = e := by
  obtain ⟨Φ, hΦ⟩ := IdemSupport.exists_comp D
  obtain ⟨ε, hε⟩ := IdemSupport.exists_placeIdem (D := D) (P.under (𝓞 D.host.F))
  obtain ⟨h0, h1, h2⟩ := IdemSupport.place_comp hΦ hε
  have hc : P = IdemSupport.cP P := (IdemSupport.isConjPl_iff P P).1 hP
  have hd : IdemSupport.IsDelta Φ P (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) ε) :=
    ⟨h0, h1 P rfl, fun Q hQ => h2 Q fun h => (IdemSupport.eq_or_eq_cP h).elim hQ fun h => hQ (h.trans hc.symm)⟩
  have hi := IdemSupport.place_idem hΦ hε
  have ht := (IdemSupport.tie_iff hΦ hi h0 P).2 hd
  refine ⟨_, Or.inr ⟨rfl, ⟨_, ε, hε, rfl⟩, ht⟩, fun f => ⟨fun hf => ?_, ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · obtain ⟨k1, ⟨v, ε', hε', k2⟩, kt⟩ := hf
    refine IdemSupport.delta_unique hΦ ((IdemSupport.tie_iff hΦ k1 ?_ P).1 kt) hd
    rcases k2 with ⟨k2, k3⟩ | k2
    · have : f = (f + cA D f) * f := by linear_combination -k1 - k2
      rw [this, k3, RingHom.map_mul, (IdemSupport.place_comp hΦ hε').1, zero_mul]
    · rw [k2, (IdemSupport.place_comp hΦ hε').1]
  · rintro rfl
    exact ⟨hi, ⟨_, ε, hε, Or.inr rfl⟩, ht⟩
  · rintro ⟨ε', hε', rfl⟩
    rw [IdemSupport.placeIdem_unique hε' hε]
  · rintro rfl
    exact ⟨ε, hε, rfl⟩
theorem isLocF_iff (V : HSp D) {P : Pl D.host.E} (hP : IsConjPl P P) (x : Bridge.Gf V) :
    IndefiniteRowSideFullHecke.InertSphericalIndices.IsLocF V P x ↔ IndefiniteRowSideFullHecke.LocalHeckeLifts.IsLocAt V P x := by
  obtain ⟨e, -, h1, h2⟩ := exists_idem hP
  constructor
  · rintro ⟨α, ⟨hα, ε, hε, hs⟩, hx⟩
    exact ⟨_, α, (h1 _).2 ((h2 _).1 ⟨ε, hε, rfl⟩), hα, hs, hx⟩
  · rintro ⟨f, α, hf, hα, hs, hx⟩
    obtain ⟨ε, hε, rfl⟩ := (h2 f).2 ((h1 f).1 hf)
    exact ⟨α, ⟨hα, ε, hε, hs⟩, hx⟩
section At
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
def forget (R : RealDat D A Ks) (j : Fin D.R.m) (t : T) : IndefiniteRowSideFullHecke.LocalHeckeLifts.SphOp R j t → IndefiniteRowSideFullHecke.InertSphericalIndices.SphIx A j t :=
  Sum.map id fun a => ⟨(a.1.1, a.1.2.1), (isInertPl_iff _).2 a.2.1, (isLocF_iff _ a.2.1 _).2 a.2.2.2.2.1⟩
open Classical in

def dropInert (R : RealDat D A Ks) : RealDat D A Ks := { R with Sb := R.Sb.filter fun P => ¬ IsConjPl P P }
end At
end GlobalTheory.HeckeLiftsCompare
end


