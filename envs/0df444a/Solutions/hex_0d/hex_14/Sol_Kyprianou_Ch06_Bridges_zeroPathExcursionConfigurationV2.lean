-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.zeroPathExcursionConfigurationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:59:24.84284+00:00
-- url     : https://prove2.me/submissions/70a89007-92bc-4b16-93bd-a757d006c1b7

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Theorems.hex_80.hex_fa.Thm_Kyprianou_Ch06_Bridges_clockPlateauInteriorNoContactV2
import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A path identically zero with the required clock support has no excursions,
and its total clock is infinite whenever a finite ceiling would be attained. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (hz : ∀ t, X t w = 0) (hm : Monotone (fun t => L t w))
    (hs : HasLocalTimeSupportAtMaximum X L w)
    (hatt : totalLocalTimeV2 L w ≠ ⊤ → ∃ T : NNReal, ∀ t, L t w ≤ L T w) :
    totalLocalTimeV2 L w = ⊤ ∧ terminalExcursionV2 X L w = none ∧
      preterminalExcursionConfigurationV2 X L w = 0 := by
  classical
  have hmax (t : NNReal) : runningMaximum X t w = 0 := by
    unfold runningMaximum
    have he : (fun s : NNReal => X s w) '' Icc 0 t = {0} := by
      ext x
      constructor
      · rintro ⟨r,hr,rfl⟩
        exact mem_singleton_iff.mpr (hz r)
      · intro hx
        exact ⟨0,⟨le_rfl,zero_le⟩,(hz 0).trans (mem_singleton_iff.mp hx).symm⟩
    rw [he]
    exact csSup_singleton (0 : Real)
  have hcontact (t : NNReal) : X t w = runningMaximum X t w := (hz t).trans (hmax t).symm
  have htop : totalLocalTimeV2 L w = ⊤ := by
    by_contra h
    obtain ⟨T,hT⟩ := hatt h
    have hconst : L T w = L T w ∧ L (T+2) w = L T w :=
      ⟨rfl,le_antisymm (hT _) (hm (by simp))⟩
    exact (Bridges.clockPlateauInteriorNoContactV2 X L w T (T+1) (T+2) (L T w)
      (by simp) (by gcongr; norm_num) hconst hs) (hcontact _)
  have hnone (s : NNReal) : indexedExcursionV2 X L s w = none := by
    unfold indexedExcursionV2 indexedExcursionDataV2
    dsimp only
    split
    · rename_i h
      obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (h.trans_le le_top))
      obtain ⟨b,hab,hb⟩ : ∃ b : NNReal, a < b ∧
          (b : WithTop NNReal) < excursionInverseClockV2 L s w := by
        by_cases hi : excursionInverseClockV2 L s w = ⊤
        · exact ⟨a+1,by simp,by rw [hi]; exact WithTop.coe_lt_top _⟩
        · obtain ⟨c,hc⟩ := WithTop.ne_top_iff_exists.mp hi
          have hac : a < c := WithTop.coe_lt_coe.mp (by rw [ha,hc]; exact h)
          obtain ⟨b,hab,hbc⟩ := exists_between hac
          exact ⟨b,hab,by rw [← hc]; exact WithTop.coe_lt_coe.mpr hbc⟩
      obtain ⟨r,har,hrb⟩ := exists_between hab
      have hsa := Bridges.inverseClockPlateauLevelV2 L w s r hm
        (by rw [← ha]; exact WithTop.coe_lt_coe.mpr har) ((WithTop.coe_lt_coe.mpr hrb).trans hb)
      have hsb := Bridges.inverseClockPlateauLevelV2 L w s b hm
        (by rw [← ha]; exact WithTop.coe_lt_coe.mpr hab) hb
      obtain ⟨v,hrv,hvb⟩ := exists_between hrb
      exact False.elim ((Bridges.clockPlateauInteriorNoContactV2 X L w r v b s
        hrv hvb ⟨hsa,hsb⟩ hs) (hcontact v))
    · rfl
  refine ⟨htop,by simp [terminalExcursionV2,htop],?_⟩
  unfold preterminalExcursionConfigurationV2
  haveI : IsEmpty {a : NNReal × ExcursionMarkV2 // 0 < a.1 ∧
    (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
    indexedExcursionV2 X L a.1 w = some a.2} := ⟨fun a => by
      have h := a.property.2.2
      rw [hnone] at h
      contradiction⟩
  ext A hA
  rw [Measure.sum_apply _ hA]
  change (∑' a : {a : NNReal × ExcursionMarkV2 // 0 < a.1 ∧
    (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
    indexedExcursionV2 X L a.1 w = some a.2}, Measure.dirac a.val A) = 0
  exact tsum_empty
