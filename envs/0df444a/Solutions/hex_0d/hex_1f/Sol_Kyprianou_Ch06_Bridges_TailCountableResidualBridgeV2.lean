-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailCountableResidualBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T16:51:00.442454+00:00
-- url     : https://prove2.me/submissions/7082f0ae-7913-47b8-88ea-775ee0a2ebb5

import Mathlib
import Theorems.hex_88.hex_59.Thm_Kyprianou_Ch06_Bridges_TailCountableImageV2
import Theorems.hex_31.hex_9a.Thm_Kyprianou_Ch06_Bridges_ResidualTopCaseV2
set_option autoImplicit false
open Set MeasureTheory

theorem solution (E : Type) [MeasurableSpace E] (s : NNReal) (l : WithTop NNReal) :
    (∀ A : Set (NNReal × E), A.Countable → ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable) ∧
    ((fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅) ∧
    (l = ⊤ → (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤) ∧
    (∀ r : NNReal, l = (r : WithTop NNReal) →
      (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) =
        ((r - s : NNReal) : WithTop NNReal)) ∧
    (∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r →
      ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = (r : WithTop NNReal)) := by
  have hcount_full := Kyprianou.Ch06.Bridges.TailCountableImageV2 E s
  have hcount : ∀ A : Set (NNReal × E), A.Countable →
      ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable := hcount_full.1
  have hempty : (fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅ := by
    have he := hcount_full.2.1
    exact he
  have hres_full := Kyprianou.Ch06.Bridges.ResidualTopCaseV2 l s
  have htop : l = ⊤ →
      (if l = ⊤ then (⊤ : WithTop NNReal) else
        ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤ := hres_full.1
  have hfin : ∀ r : NNReal, l = (r : WithTop NNReal) →
      (if l = ⊤ then (⊤ : WithTop NNReal) else
        ((l.untopD 0 - s : NNReal) : WithTop NNReal)) =
        ((r - s : NNReal) : WithTop NNReal) := by
    intro r hr
    have h2 := hres_full.2.1 r hr
    exact h2
  have hadd : ∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r →
      ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) =
        (r : WithTop NNReal) := by
    intro r hr hs
    have h3 := hres_full.2.2.1 r hr hs
    exact h3
  have hle_aux : ∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r →
      s ≤ r ∧ r - s ≤ r := by
    intro r hr hs
    have h4 := hres_full.2.2.2 r hr hs
    exact h4
  have hrestate : (∀ A : Set (NNReal × E), A.Countable →
      ((fun a : NNReal × E => (a.1 - s, a.2)) '' A).Countable) ∧
      ((fun a : NNReal × E => (a.1 - s, a.2)) '' (∅ : Set (NNReal × E)) = ∅) :=
    ⟨hcount, hempty⟩
  exact ⟨hcount, hempty, htop, hfin, hadd⟩
