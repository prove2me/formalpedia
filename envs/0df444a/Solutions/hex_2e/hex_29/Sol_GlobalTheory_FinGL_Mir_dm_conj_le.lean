-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.dm_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:01:22.925335+00:00
-- url     : https://prove2.me/submissions/9d08a474-4c87-44c3-8878-6e816ac7db24

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
import Theorems.hex_9f.hex_15.Thm_GlobalTheory_FinGL_Mir_finrank_eig_conj_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
variable [FiniteDimensional ℂ V]
omit [Fintype F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution {H H' : Subgroup (GL (Fin n) F)} {f f' : GL (Fin n) F → F} {g : GL (Fin n) F} (hg : g ∈ P)
    (h : ∀ s ∈ H', g⁻¹ * s * g ∈ H ∧ f (g⁻¹ * s * g) = f' s) : dm π ψ H f ≤ dm π ψ H' f' :=
  finrank_eig_conj_le π (⟨g, hg⟩ : P) fun s hs => ⟨(h s hs).1, congrArg ψ (h s hs).2⟩
end GlobalTheory.FinGL.Mir
