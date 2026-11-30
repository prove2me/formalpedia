-- Prove2me | Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
-- name    : Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T18:14:05.153255+00:00
-- url     : https://prove2.me/theorems/aec96c3f-01a5-4542-ad8c-26417ec879d4
-- title:
--   Lemma CSharp G
-- statement:
--   Definitions and structural lemmas for Lemma CSharp G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachModuleLifts/WachModuleProofs/LemmaCSharpG.lean

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
namespace Formalism.CL
namespace CSharpG
def Bd (p : ℕ) [Fact p.Prime] (α c : ℝ) (f : PowerSeries ℚ_[p]) : Prop :=
  ∀ b : ℕ, ‖coeff b f‖ ≤ (p : ℝ) ^ (α * b + c)
def Dg (p : ℕ) [Fact p.Prime] (D : ℕ) (f : PowerSeries ℚ_[p]) : Prop := ∀ b, D < b → coeff b f = 0
variable {p : ℕ} [hp : Fact p.Prime]
def hh (p : ℕ) [Fact p.Prime] (g : ℕ) : PowerSeries ℚ_[p] :=
  C ((p : ℚ_[p]) ^ (p - 1)) * (uu p g ^ p - uu p g ^ (p - 1))
structure Level (p : ℕ) [Fact p.Prime] (g : ℕ) : Prop where
  bd : Bd p (1 / (p : ℝ) ^ g) 0 (uu p g)
  dg : Dg p (p ^ g) (uu p g)
  top : coeff (p ^ g) (uu p g) = (p : ℚ_[p])⁻¹
  c0 : coeff 0 (uu p g) = 0 ∨ coeff 0 (uu p g) = 1
structure HFacts (p : ℕ) [Fact p.Prime] (g : ℕ) : Prop where
  bd : Bd p (1 / (p : ℝ) ^ g) (-((p - 1 : ℕ) : ℝ)) (hh p g)
  dg : Dg p (p ^ (g + 1)) (hh p g)
  top : coeff (p ^ (g + 1)) (hh p g) = (p : ℚ_[p])⁻¹
  c0 : coeff 0 (hh p g) = 0
def TT (p : ℕ) [Fact p.Prime] (g : ℕ) : PowerSeries ℚ_[p] := C ((p:ℚ_[p])⁻¹) * X ^ (p ^ (g + 1))
end CSharpG
end Formalism.CL


