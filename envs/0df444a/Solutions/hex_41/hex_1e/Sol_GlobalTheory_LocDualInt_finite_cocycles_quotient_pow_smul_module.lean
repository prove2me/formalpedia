-- Prove2me | solution 1 for GlobalTheory.LocDualInt.finite_cocycles_quotient_pow_smul_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:13.422266+00:00
-- url     : https://prove2.me/submissions/b2322835-8a20-45f9-8f66-63a710bdd287

import Mathlib
import Definitions.hex_09.hex_e1.Def_Formalism_WachLatticeTwists_LatticeDualFibres_FibreDualStable
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_30.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FactorMemCocyclesPowQuot
import Definitions.hex_3b.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1H2Local
import Definitions.hex_69.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteCocyclesQuotientPowSmulModule
import Theorems.hex_0d.hex_13.Thm_GlobalTheory_LocDualInt_finite_cocycles_of_finite_h1
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_LocDualInt_toZModRep_apply
import Theorems.hex_d5.hex_e0.Thm_GlobalTheory_LocDualInt_contAction_toZModRep
import Theorems.hex_d1.hex_f4.Thm_GlobalTheory_LocDualInt_cocycles_subset_image_toZModRestriction
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_e8.hex_a3.Thm_GlobalTheory_LocDualInt_mk_qlift
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_LocDualInt_quotRep_mk
import Theorems.hex_25.hex_49.Thm_GlobalTheory_LocDualInt_smul_mem_powSub
import Theorems.hex_30.hex_8f.Thm_GlobalTheory_finite_H1_H2_of_localTateDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] GlobalTheory.LocDualInt.mk_qlift
attribute [local simp] GlobalTheory.LocDualInt.quotRep_mk


attribute [local simp] GlobalTheory.LocDualInt.toZModRep_apply

set_option autoImplicit false
open Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.Gal GlobalTheory.LocDualInt
open Formalism.NG (KO)
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LocDualInt
namespace GlobalTheory.LocDualInt
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ∀ {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M] [CompactSpace M], FiniteDimensional ℚ_[p] K → (p : O) ∈ IsLocalRing.maximalIdeal O → ∀ (i : G ≃ₜ* Formalism.GaloisCohomology.GK p K) (ρ : Representation O G M), ContAction ρ → ∀ ϖ : O, Irreducible ϖ → (∀ n : ℕ, IsOpen ((powSub (M := M) ϖ n : Submodule O M) : Set M)) → ∀ n : ℕ, (Z1 (quotRep ρ ϖ n) : Set (G → M ⧸ powSub (M := M) ϖ n)).Finite := by
  intro hT p _ K O _ _ _ G _ _ M _ _ _ _ _ _ hK hp i ρ hρ ϖ hϖ hopen n
  have hmk := Submodule.isOpenQuotientMap_mkQ (powSub (M := M) ϖ n)
  haveI hdisc : DiscreteTopology (M ⧸ powSub (M := M) ϖ n) := by
    rw [discreteTopology_iff_isOpen_singleton_zero, ← hmk.isQuotientMap.isOpen_preimage]
    convert hopen n using 1
    ext x
    simp [Submodule.Quotient.mk_eq_zero]
  haveI : CompactSpace (M ⧸ powSub (M := M) ϖ n) :=
    ⟨by simpa [hmk.surjective.range_eq] using isCompact_univ.image hmk.continuous⟩
  haveI : Finite (M ⧸ powSub (M := M) ϖ n) := finite_of_compact_of_discrete
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (M ⧸ powSub (M := M) ϖ 0) := by
      refine ⟨fun a b => ?_⟩
      induction a using Submodule.Quotient.induction_on with | _ x => ?_
      induction b using Submodule.Quotient.induction_on with | _ y => ?_
      rw [Submodule.Quotient.eq]
      exact mem_powSub.2 ⟨x - y, by simp⟩
    exact Set.Subsingleton.finite fun f _ g _ => Subsingleton.elim f g
  obtain ⟨a, ha⟩ := (Ideal.mem_span_singleton'.1 (hϖ.maximalIdeal_eq ▸ hp))
  have kill : ∀ x : M ⧸ powSub (M := M) ϖ n, (p ^ n) • x = 0 := by
    intro x
    induction x using Submodule.Quotient.induction_on with | _ y => ?_
    rw [← Nat.cast_smul_eq_nsmul O, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    push_cast
    rw [← ha, mul_pow, mul_comm, mul_smul]
    exact smul_mem_powSub ϖ n _
  letI : Module (ZMod (p ^ n)) (M ⧸ powSub (M := M) ϖ n) := AddCommGroup.zmodModule kill
  haveI : ContinuousConstSMul (ZMod (p ^ n)) (M ⧸ powSub (M := M) ϖ n) :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  have hcont : ContAction ((quotRep ρ ϖ n).comp i.symm.toMonoidHom) := by
    refine continuous_prod_of_discrete_right.2 fun q => ?_
    induction q using Submodule.Quotient.induction_on with | _ x => ?_
    show Continuous fun g => quotRep ρ ϖ n (i.symm g) (Submodule.Quotient.mk x)
    simp only [quotRep_mk]
    exact hmk.continuous.comp (hρ.comp (i.symm.continuous.prodMk continuous_const))
  haveI := (GlobalTheory.finite_H1_H2_of_localTateDuality hT p K hK n (M ⧸ powSub (M := M) ϖ n)
    (toZModRep (p ^ n) ((quotRep ρ ϖ n).comp i.symm.toMonoidHom)) hn
    (contAction_toZModRep _ _ hcont)).1
  haveI := finite_cocycles_of_finite_h1 (toZModRep (p ^ n) ((quotRep ρ ϖ n).comp i.symm.toMonoidHom))
  exact ((Set.toFinite _).image _).subset (cocycles_subset_image_toZModRestriction (p ^ n) i (quotRep ρ ϖ n))
end GlobalTheory.LocDualInt
