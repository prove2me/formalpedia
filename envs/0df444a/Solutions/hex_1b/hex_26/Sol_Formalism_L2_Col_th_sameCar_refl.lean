-- Prove2me | solution 1 for Formalism.L2.Col.th_sameCar_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:48:46.002952+00:00
-- url     : https://prove2.me/submissions/726b3717-3cfb-4766-ac6a-5a845349607c

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Theorems.hex_51.hex_49.Thm_Formalism_L2_Col_th_reGL_id
import Theorems.hex_87.hex_5f.Thm_Formalism_L2_Forms_reGL_rfl
import Theorems.hex_d7.hex_4c.Thm_Formalism_L2_Forms_reL_rfl
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Col
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    {cls : Type} {stab : cls → Type} (Lb : Submodule (𝓞 E) (Fin n → E))
    (Uloc : ∀ v : HeightOneSpectrum (𝓞 F), Subgroup (GL (Fin n) (E ⊗[F] v.adicCompletion F)))
    (U : Subgroup (GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))
    (y : cls → GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (st : ∀ c, stab c → GL (Fin n) E) :
    Formalism.L2.Forms.SameCar (rfl : n = n) Lb Lb Uloc Uloc U U y y st st where
  Lb_eq := (Formalism.L2.Forms.reL_rfl Lb).symm
  Uloc_eq := fun v => by rw [th_reGL_id, Subgroup.map_id]
  U_eq := by rw [th_reGL_id, Subgroup.map_id]
  y_eq := fun c => (Formalism.L2.Forms.reGL_rfl _ (y c)).symm
  st_eq := fun c s => (Formalism.L2.Forms.reGL_rfl _ (st c s)).symm
end Formalism.L2.Col
