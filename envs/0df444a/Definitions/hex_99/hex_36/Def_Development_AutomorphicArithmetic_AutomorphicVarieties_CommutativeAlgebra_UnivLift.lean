-- Prove2me | Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:01:29.374734+00:00
-- url     : https://prove2.me/theorems/99367b5f-1f6a-5aab-b0eb-dab8505dc278
-- title:
--   Univ Lift
-- statement:
--   Definitions and structural lemmas for Univ Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/UnivLift.lean

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_21.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSpan
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_cb.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FiniteLiftDualNumberOfPhiCond
import Definitions.hex_93.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLiftDominatingPairOfMaximalIdealPowEqBot
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ExistsLimitOfSuccessiveDiffMemFiltration
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ab.hex_a6.Thm_UpperTheory_V_Alg_co_mvps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
noncomputable section
variable {O : Type} [CommRing O] [IsLocalRing O]
  {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [Fintype ι] [DecidableEq ι] {rbar : Γ →* Matrix ι ι (ResidueField O)}
  {σ : Type} (s : σ → Γ) {A A' : Type} [CommRing A] [Algebra O A] [IsCO O A] [CommRing A'] [Algebra O A'] [IsCO O A']
def cst (x : ResidueField O) : O := (residue_surjective x).choose
def IsEv (r : Lift O rbar A) (F : MvPowerSeries (σ × ι × ι) O →ₐ[O] A) : Prop :=
  ∀ t : σ × ι × ι, F (X t) = r.hom (s t.1) t.2.1 t.2.2 - algebraMap O A (cst (rbar (s t.1) t.2.1 t.2.2))
def Gen (r : Lift O rbar A) : Prop := Algebra.adjoin O {x : A | ∃ g a b, x = r.hom g a b} = ⊤
theorem IsEv.map {r : Lift O rbar A} {F : MvPowerSeries (σ × ι × ι) O →ₐ[O] A} (h : IsEv s r F)
    (f : A →ₐ[O] A') : IsEv s (r.map f) (f.comp F) := fun t => by
  rw [AlgHom.comp_apply, h t, map_sub, AlgHom.commutes, Lift.map_hom]
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [Finite σ]
instance : IsCO O (MvPowerSeries (σ × ι × ι) O) := co_mvps O O _
def Seps (rbar : Γ →* Matrix ι ι (ResidueField O)) [IsCO O (DualNumber (ResidueField O))] (s : σ → Γ) : Prop :=
  ∀ r r' : Lift O rbar (DualNumber (ResidueField O)), (∀ t, r.hom (s t) = r'.hom (s t)) → r = r'
variable [IsCO O (DualNumber (ResidueField O))]
end


