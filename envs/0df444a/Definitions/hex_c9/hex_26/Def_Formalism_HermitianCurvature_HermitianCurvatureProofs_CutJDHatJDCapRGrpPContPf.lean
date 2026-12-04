-- Prove2me | Definitions.hex_c9.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPContPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T21:43:29.505333+00:00
-- url     : https://prove2.me/theorems/c9263750-00c5-59b2-a466-45ecbc2d26d2
-- title:
--   Cut JDHat JDCap RGrp PCont Pf
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDCap RGrp PCont Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDCapRGrpPContPf.lean

import Definitions.hex_c5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPCont
import Definitions.hex_ce.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGContDiffAt
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_98.hex_44.Thm_Formalism_FourierDecayAlt_P_PBN_MC_opL_add
import Theorems.hex_28.hex_52.Thm_Formalism_FourierDecayAlt_P_PBN_MC_opL_mem
import Theorems.hex_1d.hex_0b.Thm_Formalism_FourierDecayAlt_P_PBN_MC_opL_smul
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_09.hex_3f.Thm_P2M_Formalism_FourierDecayAlt_P_S3x8_map_smul__256ab68aac63

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.CutMP
noncomputable section
namespace ContPf
section ring
variable {R : Type*} [Ring R] (a c d : ℕ → R)
def K (lo : ℕ) : ℕ → R
  | 0 => 1
  | 1 => a lo
  | n + 2 => a (lo + n + 1) * K lo (n + 1) - c (lo + n + 1) * d (lo + n) * K lo n
def Sep : Prop :=
  ∀ i j, i ≠ j → Commute (a i) (a j) ∧ Commute (a i) (c j) ∧ Commute (a i) (d j) ∧ Commute (c i) (c j) ∧
    Commute (c i) (d j) ∧ Commute (d i) (d j)
variable {a c d}
end ring
section chains
variable {R : Type*} [Ring R] (a c d : ℕ → R)
def bu : ℕ → R × R
  | 0 => (1, 0)
  | i + 1 => (a i * (bu i).1 - c i * (bu i).2, d i * (bu i).1)
def td (r : ℕ) : ℕ → Fin 2 → R
  | 0, b => if b = 0 then 1 else 0
  | 1, b => if 1 ≤ r then (if b = 0 then a (r - 1) else d (r - 1)) else 0
  | m + 2, b => if m + 2 ≤ r then a (r - (m + 2)) * td r (m + 1) b - c (r - (m + 1)) * d (r - (m + 2)) * td r m b else 0
variable {a c d}
end chains
section ops
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
def opE (l : Fin r) (i : Fin 6) : Module.End ℂ (WSm r X) where
  toFun f := ⟨opL l i f, Formalism.FourierDecayAlt.P.PBN.MC.opL_mem l i f.2⟩
  map_add' f g := Subtype.ext (Formalism.FourierDecayAlt.P.PBN.MC.opL_add l i f.2 g.2)
  map_smul' s f := Subtype.ext (Formalism.FourierDecayAlt.P.PBN.MC.opL_smul l i f.2 s)
variable (X) in

def eS (i : ℕ) (p : Fin 6) : Module.End ℂ (WSm r X) := if h : i < r then opE ⟨i, h⟩ p else 0
variable (X) in
def aS (Y : ℂ) (i : ℕ) : Module.End ℂ (WSm r X) := algebraMap ℂ _ Y + eS X i 0
end ops
section loc
variable {r : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
def Loc (T : ((Fin r → ℂ) → X) → (Fin r → ℂ) → X) : Prop :=
  ∀ f₁ f₂ x, f₁ =ᶠ[nhds x] f₂ → T f₁ =ᶠ[nhds x] T f₂
end loc
end ContPf
end
end Formalism.FourierDecayAlt.P.CutMP


