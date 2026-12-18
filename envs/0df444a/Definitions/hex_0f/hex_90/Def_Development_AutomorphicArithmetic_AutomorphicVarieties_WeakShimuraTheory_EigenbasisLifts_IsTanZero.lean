-- Prove2me | Definitions.hex_0f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_EigenbasisLifts_IsTanZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T11:24:48.681285+00:00
-- url     : https://prove2.me/theorems/0f90a913-d015-5f64-b921-19eb5ecd66b9
-- title:
--   Is Tan Zero
-- statement:
--   Definitions and structural lemmas for Is Tan Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/EigenbasisLifts/IsTanZero.lean

import Definitions.hex_1a.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_IsAlgClosureField
import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_c6.hex_45.Thm_PI_LocDualGen_FpU_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace UpperTheory.V.Ws.Eb
abbrev dF (K : Type) [CommRing K] : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K : DualNumber K →+* K)
section
variable {H K : Type} [Group H] [CommRing K] {n : ℕ}
def Full (ρ : H →* GL (Fin n) K) : Prop := Submodule.span K (Set.range (W.mat ρ)) = ⊤
def IsTan (ρ : H →* GL (Fin n) K) (y : H → Matrix (Fin n) (Fin n) K) (ρ' : H →* GL (Fin n) (DualNumber K)) : Prop :=
  ∀ g i j, (ρ' g : Matrix (Fin n) (Fin n) (DualNumber K)) i j =
    ⟨(ρ g : Matrix (Fin n) (Fin n) K) i j, (y g * (ρ g : Matrix (Fin n) (Fin n) K)) i j⟩
end
structure IsAdExt {l : ℕ} [Fact l.Prime] (F : W.GFrame l) {K : Type} [CommRing K] {n : ℕ} (ρ : F.G₀ →* GL (Fin n) K)
    (P : GL (Fin n) K) (R : Representation K F.Γ (Matrix (Fin n) (Fin n) K)) : Prop where
  ad : ∀ (g : F.G₀) X, R g X = Loc.adGL ρ g X
  c : ∀ X, R F.c X = -((P⁻¹ : GL (Fin n) K) * Xᵀ * (P : Matrix (Fin n) (Fin n) K))
end UpperTheory.V.Ws.Eb
end


