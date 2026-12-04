-- Prove2me | solution 1 for GlobalTheory.PstLaws.wdN_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:27:55.293918+00:00
-- url     : https://prove2.me/submissions/abedb849-4323-4104-b3c7-9e85d36cc66a

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Theorems.hex_6a.hex_2b.Thm_GlobalTheory_PstLaws_exists_mul_pow_eq_smul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_07.hex_1d.Thm_GlobalTheory_PstFaithful_eq_zero_of_wdMk_phiD_pow
import Theorems.hex_3c.hex_03.Thm_GlobalTheory_Pst_monD_phiD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstLaws
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {K LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V)
variable [FiniteDimensional ↥LL.1 V]
variable (ι : Om l ≃+* ℂ)
omit [FiniteDimensional ↥LL.1 V]
namespace GlobalTheory.PstLaws
theorem _root_.solution : wdN P ι ρ = 0 ↔ monD P ρ = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    refine GlobalTheory.PstFaithful.eq_zero_of_wdMk_phiD_pow l P ι K LL V ρ (monD P ρ x) fun n => ?_
    obtain ⟨c, hc, h1⟩ := exists_mul_pow_eq_smul
      (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) (monD_phiD P ρ) n x
    have h2 : wdMk P ι ρ (monD P ρ ((phiD P ρ ^ n) x)) = 0 :=
      LinearMap.congr_fun h (wdMk P ι ρ ((phiD P ρ ^ n) x))
    have h3 := (wdMk_smul P ι ρ c _).symm.trans ((congrArg (wdMk P ι ρ) h1).symm.trans h2)
    exact (smul_eq_zero.mp h3).resolve_left
      ((_root_.map_ne_zero ι).mpr fun h0 => hc (Subtype.ext h0))
  · intro h
    refine wd_ext P ι ρ fun x => ?_
    rw [wdN_mk, h]
    exact wdMk_zero P ι ρ
end GlobalTheory.PstLaws
