-- Prove2me | Definitions.hex_b3.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocBase
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:38:09.676615+00:00
-- url     : https://prove2.me/theorems/b3a770a3-7cda-58a8-8260-dfe57285c5cf
-- title:
--   Loc Base
-- statement:
--   Definitions and structural lemmas for Loc Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/LocBase.lean

import Definitions.hex_d2.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ResidueCharMemLevelPrimes
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
import Definitions.hex_5b.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompSelf
import Definitions.hex_22.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_OnCompMap
import Definitions.hex_f9.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartL
import Definitions.hex_e3.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpChartP
import Definitions.hex_c1.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PhiCond
import Definitions.hex_c3.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_DecEmb
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Definitions.hex_a6.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivCond
import Definitions.hex_cd.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Coprod
import Definitions.hex_eb.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LiftGrading
import Definitions.hex_ae.hex_92.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartSum
import Definitions.hex_5c.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartGr
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_8a.hex_c0.Thm_UpperTheory_V_GradeZeroInterpolatingElement_wt_mem
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section Series
open MvPowerSeries
variable {O E σ τ : Type} [CommRing O] [CommRing E] [Algebra O E]
end Series
section Abstract
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
structure Pk {Γ : Type} [Group Γ] [TopologicalSpace Γ] {rbar : Γ →* M4 (ResidueField O)} (P : Cond O rbar)
    (ρ₀ : Γ →* M4 O) (n : ℤ × ℤ → ℕ) where
  B : Type
  [cB : CommRing B]
  [aB : Algebra O B]
  [coB : IsCO O B]
  W : WPres O (ℤ × ℤ) B
  wt_mem : ∀ i, W.wt i ∈ wts
  org : W.HasOrigin
  z_mem : ∀ i, W.z i ∈ maximalIdeal B
  ρ : Lift O rbar B
  rep : Represents P ρ
  hom : ∀ g i j, ρ.hom g i j ∈ W.part (wt i j)
  at0 : ∀ g i j, W.origin org (ρ.hom g i j) = ρ₀ g i j
  τ : Type
  [fτ : Fintype τ]
  u : τ → ℤ × ℤ
  φ : B →ₐ[O] MvPowerSeries τ (FractionRing O)
  chart : IsChart W.part (W.origin org) u φ
  card : ∀ j, Nat.card {i // u i = j} = n j
attribute [local instance] Pk.cB Pk.aB Pk.coB Pk.fτ
end Abstract
section Eqs
variable {R R' : Type} [CommRing R] [CommRing R']
variable {H : Type} [Group H]
def ordSet (I : Subgroup H) (ps : Fin 4 → H → R) (s₀ : H) (r : H →* GradeZeroInterpolatingElement.M4 R) : Set R :=
  {x | (∃ n, x = ((r s₀).charpoly - ∏ j, (Polynomial.X - Polynomial.C (ps j s₀))).coeff n) ∨
    (∃ g i j a b, i < j ∧ x = (prj (fun a => ps a s₀) (r s₀) j * r g * prj (fun a => ps a s₀) (r s₀) i) a b) ∨
    ∃ s ∈ I, ∃ i a b, x = (prj (fun a => ps a s₀) (r s₀) i * (r s - ps i s • (1 : GradeZeroInterpolatingElement.M4 R)) *
      prj (fun a => ps a s₀) (r s₀) i) a b}
end Eqs
section Stable
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {rbar : Γ →* GradeZeroInterpolatingElement.M4 (ResidueField O)}
end Stable
section Main
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [hl : Fact l.Prime] {c : Coef l} (D : Raw Ω c)
end Main


