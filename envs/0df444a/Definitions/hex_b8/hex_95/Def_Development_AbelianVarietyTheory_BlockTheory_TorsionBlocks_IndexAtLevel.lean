-- Prove2me | Definitions.hex_b8.hex_95.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_IndexAtLevel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:00:06.201608+00:00
-- url     : https://prove2.me/theorems/b8958dec-0e52-402d-8896-e84d11481793
-- title:
--   Index At Level
-- statement:
--   Definitions and structural lemmas for Index At Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/IndexAtLevel.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
open Formalism.BasicNotions Formalism.MainNotions
variable (D : D7) (u : D.what₂.Word)
def rankAll : ℕ := Module.finrank D.what₂.LL (LT.Vl D u 0)
def rankRam : ℕ := Module.finrank D.what₂.LL (D.fm u).ramSub
def lengthN_vw (w : D.what₂.places.Pl) : ℕ∞ :=
  Module.length (LT.Ow D w) (↥(LT.Sram D u w) ⧸ (LT.Nlam D u w).comap (LT.Sram D u w).subtype)
def IsScaledU (w : D.what₂.places.Pl) (v : (D.mem u).A.vT)
    (g : (D.fm u).ramSub →ₗ[D.what₂.LL] (D.fm u).ramSub) : Prop :=
  ∀ x : (D.fm u).ramSub, (D.fm u).emb 0 (g x : LT.Vl D u 0) =
    (((D.mem u).A.T : ℂ) ^ (D.fm u).bTop ((D.fm u).tauOf w v)) •
      LT.Uop D u 0 v ((D.fm u).emb 0 (x : LT.Vl D u 0))
def topSize (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) : ℝ :=
  ((D.fm u).aTop ((D.fm u).tauOf w v) : ℝ) / (D.R.k : ℝ) + 2 * (Wtau D u ((D.fm u).tauOf w v) : ℝ)
def boundFine_vp (w : D.what₂.places.Pl) : ℝ :=
  (D.R.m : ℝ) * ∑ v ∈ LT.VVT D u w,
    ((rankAll D u : ℝ) * topSize D u w v + ((D.R.k : ℝ) - 1) * (rankRam D u : ℝ))
def boundCoarse_vp (w : D.what₂.places.Pl) : ℝ :=
  (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w, (topSize D u w v + (D.R.k : ℝ) - 1)
def boundQuoted_vp (w : D.what₂.places.Pl) : ℝ :=
  (D.R.m : ℝ) * (rankAll D u : ℝ) * ∑ v ∈ LT.VVT D u w,
    (topSize D u w v + (D.R.k : ℝ) + ((D.fm u).bTop ((D.fm u).tauOf w v) : ℝ))
def IndexAtPlace (w : D.what₂.places.Pl) : Prop :=
  LT.Nlam D u w ≤ LT.Sram D u w ∧
  ∃ (g : (D.mem u).A.vT → ((D.fm u).ramSub →ₗ[D.what₂.LL] (D.fm u).ramSub))
    (n : (D.mem u).A.vT → ℤ) (l : ℕ),
    (∀ v ∈ LT.VVT D u w, IsScaledU D u w v (g v) ∧
      D.what₂.places.val w (LinearMap.det (g v)) = ((n v : ℤ) : WithTop ℤ)) ∧
    lengthN_vw D u w = (l : ℕ∞) ∧
    (l : ℤ) = (D.R.m : ℤ) * ∑ v ∈ LT.VVT D u w, n v ∧
    (l : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * boundFine_vp D u w ∧
    boundFine_vp D u w ≤ boundCoarse_vp D u w
def IndexAtLevel : Prop :=
  ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T → IndexAtPlace D u w
def IndexAtLevelKnown : Prop :=
  ∀ w : D.what₂.places.Pl, D.what₂.places.resChar w = (D.mem u).A.T →
    LT.Nlam D u w ≤ LT.Sram D u w ∧
    ∃ l : ℕ, lengthN_vw D u w = (l : ℕ∞) ∧
      (l : ℝ) ≤ (D.what₂.places.ramIdx w : ℝ) * boundQuoted_vp D u w
def IndexAtLevelFam {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, (Fm.L x i).TuGe → ∀ u, IndexAtLevel (Fm.D x i) u
end GlobalTheory.IndefiniteRowSideFullHecke.IndexAtLevelRanks
end


