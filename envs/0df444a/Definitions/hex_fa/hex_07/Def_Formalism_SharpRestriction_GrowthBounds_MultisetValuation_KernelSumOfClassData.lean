-- Prove2me | Definitions.hex_fa.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelSumOfClassData
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:15:00.8498+00:00
-- url     : https://prove2.me/theorems/fa071e71-e182-4068-b45d-3cf3d142b18f
-- title:
--   Kernel Sum Of Class Data
-- statement:
--   Definitions and structural lemmas for Kernel Sum Of Class Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/KernelSumOfClassData.lean

import Definitions.hex_d7.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InLatCSmulC
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
def Eqv (j : ℕ) (F : X.Fm j) : Prop :=
  (∀ c (L : (X.Pj j).Tup), ¬ (X.Pj j).IsLatTup L → F c L = 0) ∧
  ∀ c (γ : (X.Lv.lev j c).Γ) (L : (X.Pj j).Tup),
    F c ((X.Lv.lev j c).smul γ L) = ((X.Lv.lev j c).χ γ : X.G.O) • (X.Lv.lev j c).actX γ (F c L)
variable {X}
variable (X)
def ERel (J : ℕ) (i0 : X.Pl → ℕ) (L'' L' : (X.Pj J).Tup) : Prop :=
  ∀ v' : Fin (X.Pj J).nV, (i0 (X.vB J v') = 0 ∧ L'' v' = L' v') ∨
    (1 ≤ i0 (X.vB J v') ∧ IsEdge p ((X.Pj J).n' v') (i0 (X.vB J v')) ⟨L'' v', L' v'⟩)
def pN (J : ℕ) (i0 : X.Pl → ℕ) (v : X.Pl) : X.G.Kf := (p : X.G.Kf) ^ (Nprime (X.G.P.lam0 v) (X.w v) J (i0 v))
variable {X}
def KSum (Y : Pend X) (j : ℕ) (cK : Y.Kc) (Cl Yb : Type) [Fintype Cl] [Fintype Yb] (wt : Cl → ℕ)
    (La : Cl → Yb → X.Lt j) : Prop :=
  (∀ x y, (X.Pj j).IsLatTup (La x y).2) ∧ (∀ x, 0 < wt x ∧ padicValNat p (wt x) ≤ X.dG j) ∧
  ∀ F ∈ X.FQ j, ∀ (c' : X.Lv.comp (j + 1)) (L' : (X.Pj (j + 1)).Tup), (X.Pj (j + 1)).IsLatTup L' →
    MvPolynomial.map (algebraMap X.G.Kf Y.Kc) (X.Kz j F c' L') =
      ∑ x : Cl, (((wt x : Y.Kc))⁻¹ * cK) • ∑ y : Yb, Y.ker j (La x y) (c', L') (F (La x y).1 (La x y).2)
def RestTmEquiv (X : Sys p) : Prop :=
  ∀ (J : ℕ) (v : X.Pl) (i : ℕ) (F : X.Fm J), Eqv X J F → Eqv X J (X.Tm v i J F)
end Formalism.MainNotions.FormalGroupSystem.Pf


