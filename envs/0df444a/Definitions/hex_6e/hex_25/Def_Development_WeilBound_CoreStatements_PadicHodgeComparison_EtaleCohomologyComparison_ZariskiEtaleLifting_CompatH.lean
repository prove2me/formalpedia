-- Prove2me | Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T06:12:57.620364+00:00
-- url     : https://prove2.me/theorems/6e252b1c-4462-53a2-a707-290f56d5fe6b
-- title:
--   Compat H
-- statement:
--   Definitions and structural lemmas for Compat H, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/CompatH.lean

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison.B
variable (l : ℕ) [Fact l.Prime]
private abbrev p2mCompatHFieldgal (l : ℕ) [Fact l.Prime] : Prop := ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
    (σ : Gal(PadicAlgCl l/K)) (hσ : ∀ x, galOC σ (κ x) = κ x) (k : Bool) {m n : ℕ} (h : n ≤ m) (j : ℕ) (x : Hc F κ k m j),
    redHc F κ k h j (galHc F κ σ hσ k m j x) = galHc F κ σ hσ k n j (redHc F κ k h j x)
private abbrev p2mCompatHFieldphi (l : ℕ) [Fact l.Prime] : Prop := ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) {m n : ℕ} (h : n ≤ m) (j : ℕ) (x : Hc F κ true m j),
    redHc F κ true h j (phiHc F κ m j x) = phiHc F κ n j (redHc F κ true h j x)
private abbrev p2mCompatHFieldpull (l : ℕ) [Fact l.Prime] : Prop := ∀ {O : Type} [CommRing O] {F F' : Fn O} (κ : O →+* OC l) (u : Fn.Map F F') (k : Bool) {m n : ℕ} (h : n ≤ m) (j : ℕ)
    (x : Hc F' κ k m j), redHc F κ k h j (pullHc κ u k m j x) = pullHc κ u k n j (redHc F' κ k h j x)
private abbrev p2mCompatHFieldcup (l : ℕ) [Fact l.Prime] : Prop := ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (k : Bool) {m n : ℕ} (h : n ≤ m) {i j s : ℕ} (e : i + j = s)
    (x : Hc F κ k m i) (y : Hc F κ k m j), redHc F κ k h s ((CH.mulP (OcA F κ k m)).cup e x y) =
      (CH.mulP (OcA F κ k n)).cup e (redHc F κ k h i x) (redHc F κ k h j y)
private abbrev p2mCompatHFieldone (l : ℕ) [Fact l.Prime] : Prop := ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) (k : Bool) {m n : ℕ} (h : n ≤ m),
    redHc F κ k h 0 (CH.oneH (OcA F κ k m)) = CH.oneH (OcA F κ k n)
private abbrev p2mCompatHFieldcmp (l : ℕ) [Fact l.Prime] : Prop := ∀ {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l) {m n : ℕ} (h : n ≤ m) (j : ℕ) (x : Hc F κ false m j),
    redHc F κ true h j ((cmpMor F κ m).pull j x) = (cmpMor F κ n).pull j (redHc F κ false h j x)
structure CompatH (l : ℕ) [Fact l.Prime] : Prop where
  gal : p2mCompatHFieldgal l
  phi : p2mCompatHFieldphi l
  pull : p2mCompatHFieldpull l
  cup : p2mCompatHFieldcup l
  one : p2mCompatHFieldone l
  cmp : p2mCompatHFieldcmp l
end CrystallineSemistableComparison.B


