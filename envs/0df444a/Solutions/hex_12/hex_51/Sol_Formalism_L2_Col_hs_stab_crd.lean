-- Prove2me | solution 1 for Formalism.L2.Col.hs_stab_crd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T20:59:35.121395+00:00
-- url     : https://prove2.me/submissions/9e0994d7-b1fb-45c5-9b73-42412513d2bd

import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualAuxiliary
import Definitions.hex_fa.hex_4a.Def_Formalism_LocalToGlobal_Columns_HsExtUHLast
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_39.hex_95.Thm_Formalism_L2_Col_rlc_ratHom_apply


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {F : Type} [Field F] [NumberField F] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution (hc : CMData F E) {V : Type} [AddCommGroup V] [Module E V] {n' n : ℕ} [NeZero n] (b : Basis (Fin n') E V) (h : n' = n)
    (g : GL (Fin n') E) (t : UF E n) (hg : Formalism.L2.Forms.reGL h E g = ((ratEquiv hc n).symm t).1) (x : V) :
    hqCrd b h ((Formalism.L2.Herm.toGLb b).symm g x) = t.1 (hqCrd b h x) := by
  have h1 := hq_reGL_mulVec b h ((Formalism.L2.Herm.toGLb b).symm g) x
  rw [MulEquiv.apply_symm_apply, hg, ← rlc_ratHom_apply hc n] at h1
  have h2 : ratHom hc n ((ratEquiv hc n).symm t) = t := (ratEquiv hc n).apply_symm_apply t
  rw [h2] at h1
  exact h1.symm
end Formalism.L2.Col
