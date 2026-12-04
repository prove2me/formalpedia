-- Prove2me | Definitions.hex_f1.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:35:35.139254+00:00
-- url     : https://prove2.me/theorems/f1c71c44-a85e-51a4-8c53-d5d885ce98a3
-- title:
--   Step Pt Rep Pf B
-- statement:
--   Definitions and structural lemmas for Step Pt Rep Pf B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfB.lean

import Mathlib
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open scoped ComplexOrder
namespace Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
section Frame
variable {n : ℕ} (ε : Fin n → Bool)
structure Fr (r k : ℕ) where
  e : Fin r → Fin n → ℂ
  fd : Fin r → Fin n → ℂ
  z : Fin n → ℂ
  wb : Fin k → Fin n → ℂ
  T : ℝ
  T_pos : 0 < T
  card : n = r + r + (1 + k)
  ee : ∀ a b, hJ ε (e a) (e b) = 0
  ff : ∀ a b, hJ ε (fd a) (fd b) = 0
  ef : ∀ a b, hJ ε (e a) (fd b) = if a = b then 1 else 0
  ez : ∀ a, hJ ε (e a) z = 0
  fz : ∀ a, hJ ε (fd a) z = 0
  zz : hJ ε z z = -(T : ℂ)
  ww : ∀ i j, hJ ε (wb i) (wb j) = if i = j then 1 else 0
  ew : ∀ a i, hJ ε (e a) (wb i) = 0
  fw : ∀ a i, hJ ε (fd a) (wb i) = 0
  zw : ∀ i, hJ ε z (wb i) = 0
variable {ε}
namespace Fr
variable {r k : ℕ} (F : Fr ε r k)
def zd : Fin n → ℂ := (-(F.T : ℂ)⁻¹) • F.z
abbrev Ix (r k : ℕ) := (Fin r ⊕ Fin r) ⊕ (Unit ⊕ Fin k)
def bv : Ix r k → Fin n → ℂ := Sum.elim (Sum.elim F.e F.fd) (Sum.elim (fun _ => F.z) F.wb)
def dv : Ix r k → Fin n → ℂ :=
  Sum.elim (Sum.elim F.fd F.e) (Sum.elim (fun _ => F.zd) F.wb)
def Fv : Fin (r + 1) → Fin n → ℂ := fam F.fd F.zd
def E0 : Fin (r + 1) → Fin n → ℂ := fam F.e 0
def yv (i0 : Fin k) (Z Aα : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (t : Fin (r + 1) → ℂ) (b : Fin (r + 1)) :
    Fin n → ℂ :=
  ∑ a, Z a b • F.Fv a + ∑ a, Aα a b • F.E0 a + t b • F.wb i0
variable (i0 : Fin k) (Z Aα : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) (t : Fin (r + 1) → ℂ)
end Fr
end Frame
section Mat
variable {m : ℕ}
end Mat
end Formalism.L2.SG.RealObj.InfCut.PtRepPf


