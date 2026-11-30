-- Prove2me | Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
-- name    : Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:35:52.745372+00:00
-- url     : https://prove2.me/theorems/af30ff17-1a00-4530-8457-5b3fb56fc9f4
-- title:
--   Top Win
-- statement:
--   Definitions and structural lemmas for Top Win, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean

import Definitions.hex_e9.hex_63.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopDefs
import Definitions.hex_d3.hex_f1.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Window
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.HC
def WinAll {eps : ℝ} (Fm : FamCore eps) : Prop := ∃ x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win
section
variable {Fam : ℝ → Type 1} (core : ∀ {eps : ℝ}, Fam eps → FamCore eps)
  (Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop)
def ChebyshevInequalityOnFamilyWindows {eps : ℝ} (Fm : Fam eps) (eD eL : ℝ) : Prop :=
  ∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, x ∈ (core Fm).Win → Tied Fm eD eL K cHH eK CL x
def ChebyshevInequalityOnWindows (Λ : Level) : Prop :=
  ∀ (eD eL eps : ℝ), 0 < eps → ∀ Fm : Fam eps, EFamC Λ (core Fm) → ChebyshevInequalityOnFamilyWindows @core @Tied Fm eD eL →
    ∃ x1 : ℝ, ∀ x ≥ x1, x ∈ (core Fm).Win → Λ.Gm x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps)
def ChebyshevInequalityAtWindowScale (la : ℝ) (Λ : Level) : Prop :=
  ∃ eD eL ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ → ∃ Fm : Fam eps, EFamC Λ (core Fm) ∧
    (core Fm).Windows la ∧ ChebyshevInequalityOnFamilyWindows @core @Tied Fm eD eL
def TiedAll (Λ : Level) : Prop :=
  ∃ eD eL ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ → ∃ Fm : Fam eps, EFamC Λ (core Fm) ∧
    WinAll (core Fm) ∧ ChebyshevInequalityOnFamilyWindows @core @Tied Fm eD eL
variable {TransportedAlt : Type} (P : ∀ {eps : ℝ}, Fam eps → TransportedAlt → Prop) (HypV : ∀ {eps : ℝ}, FamCore eps → Prop)
def ExWin (la : ℝ) (Λ : Level) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₀ → ∀ K : TransportedAlt, ∃ Fm : Fam eps, P Fm K ∧ EFamC Λ (core Fm) ∧
    (core Fm).Windows la ∧ HypV (core Fm)
def ChainWin (Λ : Level) : Prop :=
  ∃ eD eL ε₁ : ℝ, 0 < ε₁ ∧ ∀ eps : ℝ, 0 < eps → eps < ε₁ → ∃ K : TransportedAlt, ∀ Fm : Fam eps, P Fm K → EFamC Λ (core Fm) →
    HypV (core Fm) → ChebyshevInequalityOnFamilyWindows @core @Tied Fm eD eL
variable {core Tied P HypV}
end
end Formalism.HC
end


