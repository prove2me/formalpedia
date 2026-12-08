-- Prove2me | solution 1 for Formalism.L2.Col.recChainC_Kmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:08:36.472133+00:00
-- url     : https://prove2.me/submissions/5cc6d5b8-c265-43c9-9637-dd79c862117a

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
attribute [instance] LevCh.finβ LevCh.decβ
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R)
variable {W Λ}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (A : ChainArgC W Λ G u) (i : ℕ)
    (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)) (x : VV X.K (W.lamTrue u i)) :
    (recChainC hX σ₀ G u A).Kmap i c c' (evV X.emb 1 (W.lamTrue u i) σ₀ x) =
      evV X.emb 1 (W.lamTrue u (i + 1)) σ₀ ((A.kk i c.1 c'.1).k (repC c) (repC c') x) := by
  set r := σ₀ (rhoPt G.chr i (repC c) : X.K) with hr
  set r' := σ₀ (rhoPt' G.chr i (repC c') : X.K) with hr'
  have h0 : r * r' ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro h; have := rhoPt_norm G i (repC c); rw [← hr, h, norm_zero] at this; exact zero_ne_one this
    · intro h; have := rhoPt'_norm G i (repC c'); rw [← hr', h, norm_zero] at this; exact zero_ne_one this
  funext (y' : FrS X σ₀ (R.N (i + 1)))
  refine (congrArg (fun z : ℂ => (r * r') * z) (congrFun (A.unf_ev i c c' x) y')).trans ?_
  show (r * r') * ((r * r')⁻¹ * _) = _
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
end Formalism.L2.Col
