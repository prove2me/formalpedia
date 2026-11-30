-- Prove2me | Definitions.hex_88.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivEx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_UnivEx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:19:15.440129+00:00
-- url     : https://prove2.me/theorems/88089cc2-207e-5238-8db9-905a334bcb97
-- title:
--   Univ Ex
-- statement:
--   Definitions and structural lemmas for Univ Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/UnivEx.lean

import Definitions.hex_95.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_Rigid0
import Definitions.hex_d7.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoQuot
import Definitions.hex_99.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_UnivLift
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.HV
namespace UpperTheory.V.U3
section Emb
variable {m : ℕ} {A B : Type} [CommRing A] [CommRing B]
def col (s : ℤˣ) (b : Fin m) : Fin m ⊕ Fin m := if s = 1 then .inl b else .inr b
def eqs (s : ℤˣ) (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) A :=
  if s = 1 then fromBlocks (X.toBlocks₁₁ * (Jmat A m * X.toBlocks₂₂ᵀ * Jmat A m) - 1) X.toBlocks₁₂ X.toBlocks₂₁ 0
  else fromBlocks (X.toBlocks₁₂ * (Jmat A m * X.toBlocks₂₁ᵀ * Jmat A m) - 1) X.toBlocks₁₁ X.toBlocks₂₂ 0
end Emb
section Desc
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {η : Γ →* ℤˣ} {Ψ : Γ →* Oˣ}
end Desc
section Quot
variable {O : Type} [CommRing O] [IsLocalRing O] {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [Fintype ι]
  [DecidableEq ι] {rb : Γ →* Matrix ι ι (ResidueField O)}
end Quot
end UpperTheory.V.U3


