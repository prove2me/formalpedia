-- Prove2me | Definitions.hex_05.hex_ac.Def_WSubmissionThreeSumSharedReportingBankData
-- name    : WSubmissionThreeSumSharedReportingBankData
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T18:26:46.934167+00:00
-- url     : https://prove2.me/theorems/05ac1d3d-dd83-5e0e-bfc7-d720f93a6eb0
-- title:
--   W module Submission.ThreeSum.SharedReportingBankData
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_a4.Def_WSubmissionThreeSumReportingHostLevelData
import Definitions.hex_c0.hex_22.Def_WSubmissionThreeSumLightReportingCatalogIndex
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Exact retained cells of one shared reporting catalog -/

namespace ThreeSum.SharedReportingBankData

open Light SubsetAddress ReportingHostSuffix ReportingHostPrefixOrder
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostLevelData

set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

structure Tables {h J k : ℕ} (μ : ℕ → ℤ) (D : Catalog) (hk : k ≤ J)
    (f g : Finset (Fin (J*(512*h))) → ℤ) : Prop where
  index : ∃ S : List ℤ, Seg μ D.indexBase S ∧
    S.Perm (ReportingHostPackedCatalog.codes (ReportingHostPackedCatalog.prefixKey h J k) (count h k)) ∧
    S.Pairwise (· ≤ ·)
  pointers : SegN μ D.ptrBase (List.ofFn fun i : Fin (count h k) =>
    D.boxBase+i.val*stride ((J-k)*(512*h)) D.boxCut)
  boxes : ∀ i < count h k, LightBoxStages.StoredThrough μ
    (D.boxBase+i*stride ((J-k)*(512*h)) D.boxCut) D.boxCut
    (leafWeight (block_fit hk) f g ((J-k)*(512*h)) (preL h J k i) (preR h J k i))
    ((J-k)*(512*h))

structure Entry {h J k : ℕ} (μ : ℕ → ℤ) (record : ℕ) (D : Catalog) (hk : k ≤ J)
    (f g : Finset (Fin (J*(512*h))) → ℤ) : Prop where
  header : SegN μ record (D.record h k)
  tables : Tables μ D hk f g

theorem Tables.of_after {h J k low : ℕ} {μ ν : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Tables μ D hk f g)
    (heq : ∀ a, low ≤ a → ν a=μ a)
    (hindex : low ≤ D.indexBase) (hptr : low ≤ D.ptrBase) (hbox : low ≤ D.boxBase) :
    Tables ν D hk f g := by
  obtain ⟨S,hs,hperm,hsort⟩ := H.index
  refine ⟨⟨S,?_,hperm,hsort⟩,?_,?_⟩
  · intro i hi
    exact (heq _ (by omega)).trans (hs i hi)
  · intro i hi
    exact (heq _ (by omega)).trans (H.pointers i hi)
  · intro i hi
    exact ReportingHostQueryBounds.boxStored_of_on (H.boxes i hi)
      (by intro a ha _; exact heq a (by omega))

theorem Tables.of_kept {h J k bound : ℕ} {μ ν : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Tables μ D hk f g)
    (heq : Kept μ ν bound) (hindex : D.indexBase+count h k ≤ bound)
    (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Tables ν D hk f g := by
  obtain ⟨S,hs,hperm,hsort⟩ := H.index
  have hlen : S.length=count h k := hperm.length_eq.trans (ReportingHostPackedCatalog.codes_length _ _)
  refine ⟨⟨S,?_,hperm,hsort⟩,?_,?_⟩
  · intro i hi
    exact (heq _ (by rw [hlen] at hi; omega)).trans (hs i hi)
  · intro i hi
    have hi' : i < count h k := by simpa only [List.length_map,List.length_ofFn] using hi
    exact (heq _ (by omega)).trans (H.pointers i hi)
  · intro i hi
    exact ReportingHostQueryBounds.boxStored_of_on (H.boxes i hi) (by
      intro a _ ha
      exact heq a (ha.trans_le (ReportingHostCatalogSelection.selected_box_end hi hbox)))

theorem Entry.of_kept {h J k record bound : ℕ} {μ ν : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Entry μ record D hk f g)
    (heq : Kept μ ν bound) (hrecord : record+5 ≤ bound)
    (hindex : D.indexBase+count h k ≤ bound) (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Entry ν record D hk f g := by
  refine ⟨?_,H.tables.of_kept heq hindex hptr hbox⟩
  intro i hi
  have hi' : i < 5 := by simpa only [Catalog.record,List.length_map,List.length_cons,List.length_nil] using hi
  exact (heq _ (by omega)).trans (H.header i hi)

theorem Tables.reporting {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] {h J k : ℕ} {μ : ℕ → ℤ} {D : Catalog} {hk : k ≤ J}
    (p shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (q : GlobalEncoding.GlobalOutput h J)
    (H : Tables μ D hk (BlockIndexedQuery.leftSource p B b q)
      (BlockIndexedQuery.rightSource p shift C c q)) :
    ReportingHostLevelData.Stored μ D hk p shift B C b c q :=
  ⟨H.index,H.pointers,H.boxes⟩

end ThreeSum.SharedReportingBankData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


