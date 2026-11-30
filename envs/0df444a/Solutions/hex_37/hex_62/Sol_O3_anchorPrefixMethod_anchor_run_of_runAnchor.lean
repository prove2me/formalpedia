-- Prove2me | solution 1 for O3.anchorPrefixMethod_anchor_run_of_runAnchor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:55:35.695558+00:00
-- url     : https://prove2.me/submissions/eda56faa-be2d-4b0c-85a5-cc15500b7f05

import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_f1.hex_b7.Def_O3_Stage12AAnchorMachine
import Theorems.hex_6f.hex_24.Thm_O3_anchorPrefixMethod_anchorSuffix_iff
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (oracle : PairOracle d)
    (input : MethodInput d)
    (hlarge : input.eps < lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0))
    {anchorFuel : ℕ} {ar : AnchorResult d}
    (hrun : runAnchor oracle
      (anchorPrefixConfig input (oracle.value input.x0)
        (oracle.gradient input.x0)
        (lpNorm (conjugateExponent input.p) (oracle.gradient input.x0)))
      anchorFuel 0 [] = some ar) :
    (anchorPrefixMethod d).run oracle input (anchorFuel + 2) =
      some
        { returned := ar.acceptedPoint
          queries := [oracle.observe input.x0] ++ ar.observations } := by
  let G := lpNorm (conjugateExponent input.p) (oracle.gradient input.x0)
  have hnot : ¬G ≤ input.eps := not_le.mpr hlarge
  have hsuffix :=
    (anchorPrefixMethod_anchorSuffix_iff oracle input
      (oracle.value input.x0) (oracle.gradient input.x0) G
      (fuel := anchorFuel) (epoch := 0) (history := [])
      (pre := [oracle.observe input.x0])
      (result :=
        { returned := ar.acceptedPoint
          queries := [oracle.observe input.x0] ++ ar.observations })).2
      ⟨ar, by simpa only [G] using hrun, rfl⟩
  simpa [FirstOrderMethod.run, FirstOrderMethod.runFuel, anchorPrefixMethod,
    anchorPrefixAction, PairOracle.observe, G, hnot, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using hsuffix
end O3
