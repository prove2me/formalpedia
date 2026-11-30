-- Prove2me | Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:19:21.45393+00:00
-- url     : https://prove2.me/theorems/4c43bb46-fe6c-5898-80cd-b567ccc0b3c2
-- title:
--   Fv
-- statement:
--   Definitions and structural lemmas for Fv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IrreducibleParity/Fv.lean

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable (O : Type) [CommRing O] {K : Type} [Field K] [Algebra O K] (τ : K)
def Gen (S : Set (Etau K τ)) (y : (Etau K τ)ˣ) : Prop :=
  (y : Etau K τ) ∈ S ∧ ∀ w ∈ S, IsIntegral O (((y⁻¹ : (Etau K τ)ˣ) : Etau K τ) * w)
def Gs (t : K) (a : (Etau K τ)ˣ) : Set (Set (Etau K τ)) :=
  {S | IsFixP O τ t S ∧ ∃ c ∈ Cint O τ, Gen O τ S (a * c)}
def Fv : Set (Set (Set (Etau K τ))) :=
  {X | ∃ S, IsLat O τ S ∧ (∀ y ∈ S, ω * y ∈ S) ∧ (∃ c ∈ Cint O τ, Gen O τ S c) ∧ X = cls τ S}
end UpperTheory.V.Z.Sym.Loc.PS


