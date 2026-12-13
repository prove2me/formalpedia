-- Prove2me | Definitions.hex_d0.hex_e1.Def_DynApproxIdx_Main_NativeReadyWindowTotalSize
-- name    : DynApproxIdx_Main_NativeReadyWindowTotalSize
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:05:05.441388+00:00
-- url     : https://prove2.me/theorems/d0e18927-ff92-5e89-853e-100ca734acfa
-- title:
--   Total patch-window size across a parse hierarchy
-- statement:
--   Across a hierarchy of height H, if each ready window spells at most its initial edit length plus twice its level and each side has at most one boundary token, the sum of all old and new window sizes is at most H times the sum of the initial lengths, four H, and four.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_ready_window_size and the per-level patch-length bounds of native_parse_patch_schedule.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeReadyWindowTotalSize
open NativeExecutePatchPair

/-- Sum the physical sizes of all old and new ready windows from levelwise token bounds. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root H : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (rawOld rawNew : ℕ),
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Ready σ B top root .new (e j) (y j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → (x j).text.length ≤ rawOld + 2*j) →
    (∀ j, j < H → (y j).text.length ≤ rawNew + 2*j) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    Finset.sum (Finset.range H) (fun j => (x j).size (e j) + (y j).size (e j)) ≤
      H * (rawOld + rawNew + 4*H + 4)

end DynApproxIdx.Main.NativeReadyWindowTotalSize


