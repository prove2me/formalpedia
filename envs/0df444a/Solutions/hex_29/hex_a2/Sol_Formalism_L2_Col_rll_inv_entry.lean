-- Prove2me | solution 1 for Formalism.L2.Col.rll_inv_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:56:30.39446+00:00
-- url     : https://prove2.me/submissions/f46754d5-c90d-43e4-b2fa-5e5ded8cbae0

import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_f5.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelLocK
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} (π : 𝓞 E) (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
namespace Formalism.L2.Col
theorem _root_.solution {g : GL (Fin n) Rv} (hg : g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F))
    (i j : Fin n) : ((g⁻¹ : GL (Fin n) Rv) : Matrix (Fin n) (Fin n) Rv) i j =
      sigR hc.sig (v.adicCompletion F) ((g : Matrix (Fin n) (Fin n) Rv) j i) := by
  have hm : cT (sigR hc.sig (v.adicCompletion F)) (g : Matrix (Fin n) (Fin n) Rv) *
      (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) (v.adicCompletion F)) * (g : Matrix (Fin n) (Fin n) Rv) =
      (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) (v.adicCompletion F)) := hg
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at hm
  rw [Matrix.coe_units_inv, Matrix.inv_eq_left_inv hm]
  rfl
end Formalism.L2.Col
