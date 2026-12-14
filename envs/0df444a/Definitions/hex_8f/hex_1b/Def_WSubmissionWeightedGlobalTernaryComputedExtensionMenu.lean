-- Prove2me | Definitions.hex_8f.hex_1b.Def_WSubmissionWeightedGlobalTernaryComputedExtensionMenu
-- name    : WSubmissionWeightedGlobalTernaryComputedExtensionMenu
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:51:12.475135+00:00
-- url     : https://prove2.me/theorems/8f1b2001-db7a-5f94-8262-63af82545d46
-- title:
--   W module Submission.Weighted.Global.TernaryComputedExtensionMenu
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_10.hex_03.Def_WSubmissionThreeSumTernaryActualSeedEnumeration
import Definitions.hex_d4.hex_2f.Def_WSubmissionWeightedGlobalTernaryArenaFamilyBudget
import Definitions.hex_46.hex_3d.Def_WSubmissionWeightedGlobalLightTernaryGlobalPreludeProof
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalComputedExtensionMenu
open Polynomial TernaryExtensionEncoding LightExtensionBackendLayout
set_option maxHeartbeats 3000000
variable {p : ℕ} [Fact p.Prime]

abbrev modulus (p d c : ℕ) [Fact p.Prime] : (ZMod p)[X] := monicOfCode d c

theorem monic (d c : ℕ) : (modulus p d c).Monic := monicCandidate_monic _

@[simp] theorem degree (d c : ℕ) : (modulus p d c).natDegree=d := monicCandidate_degree _

/-- A proof-level finite enumeration of the particular field actually found
by the backend. It introduces no runtime table or advice. -/
instance fieldFintype (d c : ℕ) : Fintype (AdjoinRoot (modulus p d c)) :=
  Fintype.ofEquiv (Fin (modulus p d c).natDegree→ZMod p) (coefficients (monic (p:=p) d c)).symm.toEquiv

variable {d c : ℕ} [Fact (Irreducible (modulus p d c))]

def seeds : (AdjoinRoot (modulus p d c)×AdjoinRoot (modulus p d c))≃Fin ((p^d)*(p^d)) :=
  (TernaryActualSeedEnumeration.equiv (monic (p:=p) d c)).trans (finCongr (by rw [degree]))

@[simp] theorem seeds_val (pair : AdjoinRoot (modulus p d c)×AdjoinRoot (modulus p d c)) :
    (seeds pair).val=(TernaryActualSeedEnumeration.equiv (monic (p:=p) d c) pair).val := rfl

def functional (hd : 0<d) : AdjoinRoot (modulus p d c)→ₗ[ZMod p] ZMod p :=
  constantCoefficient (monic (p:=p) d c) (by simpa only [degree] using hd)

theorem functional_ne_zero (hd : 0<d) : (functional (p:=p) (c:=c) hd)≠0 :=
  constantCoefficient_ne_zero (monic (p:=p) d c) _

theorem field_card : Fintype.card (AdjoinRoot (modulus p d c))=p^d := by
  simpa only [Nat.card_eq_fintype_card,degree] using extension_card (monic (p:=p) d c)

/-- The literal q² menu read is the exact coefficient of the corresponding
proof-level field pair, including the physical digit-coordinate reversal. -/
theorem coefficient_read {base J : ℕ} (hd : 0<d) (μ : ℕ→ℤ)
    (H : LightWeightedGlobalGlobalPreludeProof.Menu μ base d p (p^d) J c)
    (ordinal : ℕ) (ho : ordinal<(p^d)*(p^d)) (k : ℕ) (hk : k<J+2) :
    μ (physical base d (p^d) J+ordinal*(J+2)+k)=
      ((TernaryOriginalRowMenu.seedRow (J+2) (functional (p:=p) (c:=c) hd)
        (WeightedGlobalArenaFamilyBudget.seedAt (seeds (p:=p) (d:=d) (c:=c)) ordinal)
        (digitOrder J ⟨k,hk⟩)).val : ℤ) := by
  let hf := monic (p:=p) d c
  let pair := WeightedGlobalArenaFamilyBudget.seedAt (seeds (p:=p) (d:=d) (c:=c)) ordinal
  have hp : (seeds (p:=p) (d:=d) (c:=c) pair).val=ordinal := by
    simp [pair,WeightedGlobalArenaFamilyBudget.seedAt,dif_pos ho]
  have he := TernaryActualSeedEnumeration.matrix_row hf
    (show 0<(modulus p d c).natDegree by simpa only [degree] using hd) J pair.1 pair.2 ⟨k,hk⟩
  have hi : (TernaryActualSeedEnumeration.equiv hf pair).val=ordinal := by
    simpa only [seeds_val,hf] using hp
  rw [H ordinal ho k hk]
  exact_mod_cast (by simpa only [degree,hi,functional,hf,pair,LightExtensionBackend.modulusMonic,LightExtensionBackendLayout.factor,Prod.eta] using he)

end ThreeSum.WeightedGlobalComputedExtensionMenu
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


