-- Prove2me | Definitions.hex_c3.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedUniv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedUniv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:42.613229+00:00
-- url     : https://prove2.me/theorems/c3fa3741-6bbc-5020-9ce8-5697910b0eca
-- title:
--   Framed Univ
-- statement:
--   Definitions and structural lemmas for Framed Univ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/FramedUniv.lean

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_05.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoEvLow
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_1a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoSurj
import Definitions.hex_4f.hex_3f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoRes
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
section
variable {O : Type} [CommRing O] [IsLocalRing O]
noncomputable def Ca (O : Type) [CommRing O] (σ R : Type) [CommRing R] [Algebra O R] : R →ₐ[O] MvPowerSeries σ R :=
  IsScalarTower.toAlgHom O R (MvPowerSeries σ R)
end
section
variable {O : Type} [CommRing O] [IsLocalRing O] {R : Type} [CommRing R] [Algebra O R]
def Cut (O R : Type) [CommRing O] [IsLocalRing O] [CommRing R] [Algebra O R]
    (P : ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'], (R →ₐ[O] R') → Prop) : Prop :=
  ∃ I : Ideal R, ∀ (R' : Type) [CommRing R'] [Algebra O R'] [IsCO O R'] (f : R →ₐ[O] R'),
    P R' f ↔ ∀ x ∈ I, f x = 0
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup X] {w : ι → X} (Φ : FormData O w) [IsCO O R]
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {rbar : Γ →* Matrix ι ι (ResidueField O)}
variable [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
end
section
variable {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {rbar : Γ →* Matrix ι ι (ResidueField O)}
end


