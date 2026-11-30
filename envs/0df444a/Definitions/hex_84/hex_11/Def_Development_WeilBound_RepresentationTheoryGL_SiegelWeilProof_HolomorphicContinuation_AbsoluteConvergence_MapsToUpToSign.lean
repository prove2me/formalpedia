-- Prove2me | Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:33.684837+00:00
-- url     : https://prove2.me/theorems/84118ca5-7fde-5dfb-b6bb-2a00b031e23e
-- title:
--   Maps To Up To Sign
-- statement:
--   Definitions and structural lemmas for Maps To Up To Sign, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/MapsToUpToSign.lean

import Mathlib
import Definitions.hex_1e.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TopSing
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
instance m2SC (n : ℕ) : SecondCountableTopology (M2 n) :=
  inferInstanceAs (SecondCountableTopology (Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℂ))
theorem kr_inv_val (n : ℕ) (k : KR n) : (((k : GR n) : GL (Fin n ⊕ Fin n) ℂ)⁻¹).val = (mR (k : GR n))ᴴ := by
  have hk : (mR (k : GR n))ᴴ * mR (k : GR n) = 1 := (show InK (mR (k : GR n)) from k.2).2
  have hu : mR (k : GR n) * (((k : GR n) : GL (Fin n ⊕ Fin n) ℂ)⁻¹).val = 1 := Units.mul_inv _
  calc (((k : GR n) : GL (Fin n ⊕ Fin n) ℂ)⁻¹).val
      = (mR (k : GR n))ᴴ * mR (k : GR n) * (((k : GR n) : GL (Fin n ⊕ Fin n) ℂ)⁻¹).val := by
        rw [hk, one_mul]
    _ = (mR (k : GR n))ᴴ := by rw [mul_assoc, hu, mul_one]
theorem kr_inducing (n : ℕ) : Topology.IsInducing (fun k : KR n => mR (k : GR n)) := by
  have hemb : Topology.IsInducing
      (fun k : KR n => Units.embedProduct _ ((k : GR n) : GL (Fin n ⊕ Fin n) ℂ)) :=
    Units.isEmbedding_embedProduct.isInducing.comp
      (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal)
  refine Topology.IsInducing.of_comp (g := fun M : M2 n => (M, MulOpposite.op Mᴴ)) ?_ ?_ ?_
  · exact Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  · exact continuous_id.prodMk (MulOpposite.continuous_op.comp continuous_id.matrix_conjTranspose)
  · convert hemb using 1
    funext k
    show (mR (k : GR n), MulOpposite.op (mR (k : GR n))ᴴ) =
      (((k : GR n) : GL (Fin n ⊕ Fin n) ℂ).val,
        MulOpposite.op (((k : GR n) : GL (Fin n ⊕ Fin n) ℂ)⁻¹).val)
    rw [kr_inv_val]
    rfl
instance krSC (n : ℕ) : SecondCountableTopology (KR n) := (kr_inducing n).secondCountableTopology
variable {m n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ε : Fin m → Bool} {c t : ℝ} {p q : ℕ} {e : ℤ} {sL : PX m n →ₗ[ℂ] (GR n → ℂ)}
  {ρ : GR n → PX m n →ₗ[ℂ] PX m n} {Pp Γ : Subgroup G} {ι : GR n →* G} {s₀ : ℂ} {Ht : G → ℝ≥0}
  {sec I : PX m n →ₗ[ℂ] (G → ℂ)} {Λ : Set ((G → ℂ) → ℂ)}
end PositivityTheory.Rg.Sw.AbsSt.Vac


