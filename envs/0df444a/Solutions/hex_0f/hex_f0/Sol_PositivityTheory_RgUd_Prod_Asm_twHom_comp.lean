-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.twHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:35:21.438265+00:00
-- url     : https://prove2.me/submissions/bb43dcaf-51d2-46a8-a8f8-66179a932209

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {G M V W Z : Type} [Group G] [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {τ : Representation ℂ G Z} (N : Subgroup G)
    (θ : N →* ℂˣ) (s : M →* G) (hs : ∀ (m : M) (n : N), ∃ h : s m * (n : G) * (s m)⁻¹ ∈ N, θ ⟨_, h⟩ = θ n)
    (f : ρ.IntertwiningMap σ) (g : σ.IntertwiningMap τ) (f' : ρ.IntertwiningMap τ) (h : ∀ v, f' v = g (f v))
    (x : TwJacquet ρ N θ) : twHom N θ s hs f' x = twHom N θ s hs g (twHom N θ s hs f x) := by
  induction x using Submodule.Quotient.induction_on with
  | H v => exact congrArg Submodule.Quotient.mk (h v)
end PositivityTheory.RgUd.Prod.Asm
