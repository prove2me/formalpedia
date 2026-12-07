-- Prove2me | Definitions.hex_b6.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_QuotientSaturatedSquareTorsionFree
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_QuotientSaturatedSquareTorsionFree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:06.903117+00:00
-- url     : https://prove2.me/theorems/b6b929a0-b484-50fe-82a9-fa7c18ad0e58
-- title:
--   Quotient Saturated Square Torsion Free
-- statement:
--   Definitions and structural lemmas for Quotient Saturated Square Torsion Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/QuotientSaturatedSquareTorsionFree.lean

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_00.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_TanGlob
import Definitions.hex_ae.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ASmooth
import Definitions.hex_f0.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CotFg
import Definitions.hex_9e.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ChartRank
import Definitions.hex_31.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSqz
import Definitions.hex_75.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerHom
import Definitions.hex_ae.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_DerExtend
import Definitions.hex_0c.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_SpansOfDer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
section
variable {O A X τ : Type} [CommRing O] [IsDomain O] [CommRing A] [Algebra O A] [AddCommGroup X]
  {𝒜 : X → Submodule O A} {x : A →ₐ[O] O} {wt : τ → X} {φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)}
noncomputable def powerSeriesCoefficientLinear (φ : A →ₐ[O] MvPowerSeries τ (FractionRing O)) (i : τ) :
    A →ₗ[O] FractionRing O :=
  ((MvPowerSeries.coeff (Finsupp.single i 1)).restrictScalars O) ∘ₗ φ.toLinearMap
end
section
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} {D : Raw Ω c}
end


