-- Prove2me | solution 1 for Formalism.L2.Col.vl_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:09:39.146828+00:00
-- url     : https://prove2.me/submissions/67476d38-7548-4a70-92dd-8b3f2e632d1c

import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_a5.hex_44.Def_Formalism_LocalToGlobal_Columns_TiedValLatG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_37.hex_aa.Thm_Formalism_L2_Col_evFr_coord
import Theorems.hex_1a.hex_a4.Thm_Formalism_L2_DIV_bc_coe
import Theorems.hex_3c.hex_ee.Thm_Formalism_UG_P_bc_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] (Pl : Rows.Places K)
  (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
  (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
  {ι : Type} [Fintype ι] {n : ℕ} (emb : ι → E →+* K) (s : K →+* ℂ)
namespace Formalism.L2.Col
theorem _root_.solution (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (B : GL (Fin n) E) (F : VV K lam) :
    evV emb J lam s F = fnOf _ (shiftOf lam) (atInf (embAt s emb) ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E))
      (MvPolynomial.map s (actP lam (vlBd emb B)⁻¹ F.1)) := by
  have h := evFr_coord (gramC J (embAt s emb)) s lam (vlBd emb B) F.1
  have e : (fun τ => (((vlBd emb B τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map s)ᵀ) =
      atInf (embAt s emb) ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) := by
    funext τ
    show ((((bc (emb τ) B)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ.map s)ᵀ =
      ((B⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (s.comp (emb τ))
    rw [← map_inv, bc_coe]
    refine Matrix.ext fun a b => ?_
    rfl
  rw [← e]
  exact h
end Formalism.L2.Col
