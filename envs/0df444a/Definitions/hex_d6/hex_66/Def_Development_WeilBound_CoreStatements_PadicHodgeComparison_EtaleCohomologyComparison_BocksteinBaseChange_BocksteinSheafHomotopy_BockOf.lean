-- Prove2me | Definitions.hex_d6.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BockOf
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BockOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:37:24.601348+00:00
-- url     : https://prove2.me/theorems/d666d5a8-c6ea-58ae-ae9d-6584388b5577
-- title:
--   Bock Of
-- statement:
--   Definitions and structural lemmas for Bock Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/BockOf.lean

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex
namespace CrystallineSemistableComparison
open GlobalTheory.EtC
def IsMulSh {Q q : ℕ} (h : q ∣ Q) (i : ℤ) (ι : (restr (ZMod.castHom h (ZMod q))).obj (tw q i) ⟶ tw Q i) : Prop :=
  ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)) (ξ : Prim q Γ(U, ⊤)), ξ.1 = ζ.1 ^ (Q / q) →
    Sec.map ι (show Sec ((restr (ZMod.castHom h (ZMod q))).obj (tw q i)) U from twGen i ξ) = (Q / q) • twGen i ζ
def IsRedSh {Q q : ℕ} (h : q ∣ Q) (i : ℤ) (π : tw Q i ⟶ (restr (ZMod.castHom h (ZMod q))).obj (tw q i)) : Prop :=
  ∀ (U : Scheme.{0}) (ζ : Prim Q Γ(U, ⊤)) (ξ : Prim q Γ(U, ⊤)), ξ.1 = ζ.1 ^ (Q / q) →
    Sec.map π (twGen i ζ) = (show Sec ((restr (ZMod.castHom h (ZMod q))).obj (tw q i)) U from twGen i ξ)
theorem dvdA (p a b : ℕ) : p ^ a ∣ p ^ (a + b) := pow_dvd_pow p (Nat.le_add_right a b)
theorem dvdB (p a b : ℕ) : p ^ b ∣ p ^ (a + b) := pow_dvd_pow p (Nat.le_add_left b a)
def InTwSeq : Prop := ∀ (p a b : ℕ) [Fact p.Prime] (i : ℤ),
  ∃ (π : tw (p ^ (a + b)) i ⟶ (restr (ZMod.castHom (dvdB p a b) (ZMod (p ^ b)))).obj (tw (p ^ b) i))
    (π' : tw (p ^ (a + b)) i ⟶ (restr (ZMod.castHom (dvdA p a b) (ZMod (p ^ a)))).obj (tw (p ^ a) i))
    (l : kernel π ⟶ (restr (ZMod.castHom (dvdA p a b) (ZMod (p ^ a)))).obj (tw (p ^ a) i)),
    IsRedSh (dvdB p a b) i π ∧ IsRedSh (dvdA p a b) i π' ∧ Epi π ∧ p ^ a • kernel.ι π = 0 ∧
      kernel.ι π ≫ π' = p ^ b • l
def InRedSh : Prop := ∀ (Q q : ℕ) [NeZero Q] [NeZero q] (h : q ∣ Q) (i : ℤ)
  (π : tw Q i ⟶ (restr (ZMod.castHom h (ZMod q))).obj (tw q i)), IsRedSh h i π →
  ∀ (E : Spc) (n : ℤ) (z : Ht Q E n i),
    restrH (ZMod.castHom h (ZMod q)) E (tw q i) n (red Q q E n i z) = HK.post _ ((chains _).obj E) π n z
end CrystallineSemistableComparison


