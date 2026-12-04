-- Prove2me | Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T13:59:49.091568+00:00
-- url     : https://prove2.me/theorems/4e26c820-b860-5ff1-8f9f-0fe1e6d24e3f
-- title:
--   Is Prime Idem Of Inert
-- statement:
--   Definitions and structural lemmas for Is Prime Idem Of Inert, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsPrimeIdemOfInert.lean

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_08.hex_d6.Thm_Formalism_DivisionValues_ReductionFirst_cO_coe
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_b0.hex_ce.Thm_GlobalTheory_IdemSupport_cO_coe
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
import Theorems.hex_ec.hex_24.Thm_GlobalTheory_IdemSupport_mem_cP
import Theorems.hex_72.hex_15.Thm_GlobalTheory_IdemSupport_under_cP
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_Mem_Chr_splitsC_main
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
namespace GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Generic
end Generic
variable {D : D7}
section Inert
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {P : Pl D.host.E}
theorem under_eq (h : IndefiniteRowSideFullHecke.InertLocalIndices.InertOver v P) : P.under (𝓞 D.host.F) = v :=
  HeightOneSpectrum.ext (v.isMaximal.eq_of_le (P.under (𝓞 D.host.F)).isPrime.ne_top
    (Ideal.map_le_iff_le_comap.1 (le_of_eq h))).symm
theorem inertOver_iff : IndefiniteRowSideFullHecke.InertLocalIndices.InertOver v P ↔ IndefiniteRowSideFullHecke.HeckeIntertwinersInert.IsInertPl P ∧ IndefiniteRowSideFullHecke.HeckeIntertwinersInert.plF P = v := by
  constructor
  · intro h
    obtain rfl := under_eq h
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact h
theorem eq_of_under (h : IndefiniteRowSideFullHecke.InertLocalIndices.InertOver v P) {Q : Pl D.host.E} (hQ : Q.under (𝓞 D.host.F) = v) : Q = P := by
  refine (GlobalTheory.IdemSupport.eq_of_le ?_).symm
  rw [← (h : _ = P.asIdeal), Ideal.map_le_iff_le_comap, ← hQ]
  exact le_rfl
theorem star_eq_conj (x : D.host.E) : star x = D.host.conj x := by
  apply D.host.φ₀.injective
  have h1 : D.host.φ₀ (D.host.conj x) = starRingEnd ℂ (D.host.φ₀ x) := Formalism.HC.HostAx.conjE_apply _ _ _
  rw [h1]
  haveI := D.host.isCMField_hostE
  exact NumberField.IsCMField.complexEmbedding_complexConj D.host.E D.host.φ₀ x
theorem offG_of_inert (h : IndefiniteRowSideFullHecke.InertLocalIndices.InertOver v P) : ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
  have key : ∀ k, ((D.host.g k : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := fun k hk => by
    have h1 := (GlobalTheory.Mem.Chr.splitsC_main D.R D.host (D.host.g k) (D.host.g_prime k) (D.nd.g_split k) P hk).2.2.1
    have h2 : GlobalTheory.IdemSupport.cP P = P := eq_of_under h ((GlobalTheory.IdemSupport.under_cP P).trans (under_eq h))
    obtain ⟨x, hx, hy⟩ := h1
    rw [← h2] at hx
    exact hy _ ((GlobalTheory.IdemSupport.cO_coe x).trans (star_eq_conj (x : D.host.E))) ((GlobalTheory.IdemSupport.mem_cP P x).1 hx)
  intro hg
  rw [Nat.cast_mul] at hg
  exact (P.isPrime.mem_or_mem hg).elim (key 0) (key 1)
end Inert
section Local
variable (V : HSp D)
def cmp (D : D7) (v : HeightOneSpectrum (𝓞 D.host.F)) :
    Af D.host.F ⊗[D.host.F] D.host.E →+* Fv D.host.F v ⊗[D.host.F] D.host.E :=
  (Algebra.TensorProduct.map (evalV D.host.F v) (AlgHom.id D.host.F D.host.E)).toRingHom
def locGrp (v : HeightOneSpectrum (𝓞 D.host.F)) : Subgroup (Bridge.Gf V) :=
  ⨅ (v') (_ : v' ≠ v), ((Formalism.UG.bc (cmp D v')).comp (finHom V).range.subtype).ker
abbrev fin : GA D V →* Bridge.Gf V := (finHom V).rangeRestrict
end Local
section Compare
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
def forget {t : T} (i : IndefiniteRowSideFullHecke.HeckeIntertwinersInert.InertIx R t) : IndefiniteRowSideFullHecke.InertLocalIndices.InertIx R t :=
  ⟨IndefiniteRowSideFullHecke.HeckeIntertwinersInert.plF i.1.1, i.1.1, i.2.1, offG_of_inert i.2.1, i.2.2.1, i.2.2.2.1, i.1.2.1, i.2.2.2.2.1⟩
def withReps {t : T} (i : IndefiniteRowSideFullHecke.InertLocalIndices.InertIx R t) (B : Finset (Bridge.Gf D.sp.X'))
    (h1 : Bridge.IsDC (IndefiniteRowSideFullHecke.InertLocalIndices.levX R t) i.x B) (h2 : ∀ a ∈ B, IndefiniteRowSideFullHecke.InertLocalIndices.LocAt D.sp.X' i.v a) :
    IndefiniteRowSideFullHecke.HeckeIntertwinersInert.InertIx R t :=
  ⟨(i.P, i.x, B), (inertOver_iff.1 i.inert).1, i.offS, i.offQ, (inertOver_iff.1 i.inert).2.symm ▸ i.loc,
    (inertOver_iff.1 i.inert).2.symm ▸ h2, h1⟩
end Compare
end GlobalTheory.HeckeRowsCompare
end


