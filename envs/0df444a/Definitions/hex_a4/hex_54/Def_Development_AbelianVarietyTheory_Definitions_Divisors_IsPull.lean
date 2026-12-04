-- Prove2me | Definitions.hex_a4.hex_54.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsPull
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T13:05:11.480148+00:00
-- url     : https://prove2.me/theorems/a4547298-7a55-51f5-a484-ef0e6591fd4b
-- title:
--   Is Pull
-- statement:
--   Definitions and structural lemmas for Is Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsPull.lean

import Mathlib
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory.Katz
namespace GlobalTheory.KatzF
variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p] {d : ℕ} {σ : Type}
variable (k) in

def sig : Fr p k →+* Fr p k := (WittVector.FractionRing.frobenius p k : Fr p k →+* Fr p k)
def twist {ι : Type} (μ : ι → MvPowerSeries σ k) : ι → MvPowerSeries σ k :=
  fun i => MvPowerSeries.map (frobenius k p) (μ i)
def powX (R : Type) [CommRing R] (σ : Type) (n : ℕ) : σ → MvPowerSeries σ R := fun i => X i ^ n
def frobS (f : MvPowerSeries (Fin d) (Fr p k)) : MvPowerSeries (Fin d) (Fr p k) :=
  subst (powX (Fr p k) (Fin d) p) (MvPowerSeries.map (sig p k) f)
def IsF {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} (h : IsLaw μ) (F : Mod p h → Mod p h) : Prop :=
  ∀ f : quasiLog p h, ∃ g : quasiLog p h, g.1 = frobS p f.1 ∧
    F (Submodule.Quotient.mk f) = Submodule.Quotient.mk g
def IsPull {e : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} {ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k}
    (hμ : IsLaw μ) (hν : IsLaw ν) (φ : Fin e → MvPowerSeries (Fin d) k) (m : Mod p hν → Mod p hμ) : Prop :=
  ∀ f : quasiLog p hν, ∃ g : quasiLog p hμ, g.1 = subst (fun j => Katz.lift p (φ j)) f.1 ∧
    m (Submodule.Quotient.mk f) = Submodule.Quotient.mk g
end GlobalTheory.KatzF


