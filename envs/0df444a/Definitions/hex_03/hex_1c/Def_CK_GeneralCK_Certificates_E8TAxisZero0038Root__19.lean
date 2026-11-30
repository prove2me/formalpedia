-- Prove2me | Definitions.hex_03.hex_1c.Def_CK_GeneralCK_Certificates_E8TAxisZero0038Root__19
-- name    : CK_GeneralCK_Certificates_E8TAxisZero0038Root__19
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T12:32:44.652428+00:00
-- url     : https://prove2.me/theorems/031ccb86-e62d-4131-8a15-9640c99d0afa
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisZero0038Root (+18 modules: GeneralCK.Certificates.E8TAxisZero0039Root, GeneralCK.Certificates.E8TAxisZero0040Root, GeneralCK.Cer…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisZero0038Root (+18 modules: GeneralCK.Certificates.E8TAxisZero0039Root, GeneralCK.Certificates.E8TAxisZero0040Root, GeneralCK.Certificates.E8TAxisZero0041Root, GeneralCK.Certificates.E8TAxisZero0042Root, GeneralCK.Certificates.E8TAxisZero0043Root, GeneralCK.Certificates.E8TAxisZero0044Root, GeneralCK.Certificates.E8TAxisZero0045Root, GeneralCK.Certificates.E8TAxisZero0046Root, GeneralCK.Certificates.E8TAxisZero0047Root, GeneralCK.Certificates.E8TAxisZero0048Root, GeneralCK.Certificates.E8TAxisZero0049Root, GeneralCK.Certificates.E8TAxisZero0050Root, GeneralCK.Certificates.E8TAxisZero0051Root, GeneralCK.Certificates.E8TAxisZero0052Root, GeneralCK.Certificates.E8TAxisZero0053Root, GeneralCK.Certificates.E8TAxisZero0054Root, GeneralCK.Certificates.E8TAxisZero0055Root, GeneralCK.Certificates.E8TAxisZero0056Root)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisZero0038Root (+18 modules: GeneralCK.Certificates.E8TAxisZero0039Root, GeneralCK.Certificates.E8TAxisZero0040Root, GeneralCK.Certificates.E8TAxisZero0041Root, GeneralCK.Certificates.E8TAxisZero0042Root, GeneralCK.Certificates.E8TAxisZero0043Root, GeneralCK.Certificates.E8TAxisZero0044Root, GeneralCK.Certificates.E8TAxisZero0045Root, GeneralCK.Certificates.E8TAxisZero0046Root, GeneralCK.Certificates.E8TAxisZero0047Root, GeneralCK.Certificates.E8TAxisZero0048Root, GeneralCK.Certificates.E8TAxisZero0049Root, GeneralCK.Certificates.E8TAxisZero0050Root, GeneralCK.Certificates.E8TAxisZero0051Root, GeneralCK.Certificates.E8TAxisZero0052Root, GeneralCK.Certificates.E8TAxisZero0053Root, GeneralCK.Certificates.E8TAxisZero0054Root, GeneralCK.Certificates.E8TAxisZero0055Root, GeneralCK.Certificates.E8TAxisZero0056Root)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisZero0038Root (+18 modules: GeneralCK.Certificates.E8TAxisZero0039Root, GeneralCK.Certificates.E8TAxisZero0040Root, GeneralCK.Certificates.E8TAxisZero0041Root, GeneralCK.Certificates.E8TAxisZero0042Root, GeneralCK.Certificates.E8TAxisZero0043Root, GeneralCK.Certificates.E8TAxisZero0044Root, GeneralCK.Certificates.E8TAxisZero0045Root, GeneralCK.Certificates.E8TAxisZero0046Root, GeneralCK.Certificates.E8TAxisZero0047Root, GeneralCK.Certificates.E8TAxisZero0048Root, GeneralCK.Certificates.E8TAxisZero0049Root, GeneralCK.Certificates.E8TAxisZero0050Root, GeneralCK.Certificates.E8TAxisZero0051Root, GeneralCK.Certificates.E8TAxisZero0052Root, GeneralCK.Certificates.E8TAxisZero0053Root, GeneralCK.Certificates.E8TAxisZero0054Root, GeneralCK.Certificates.E8TAxisZero0055Root, GeneralCK.Certificates.E8TAxisZero0056Root) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisZero0038Root (+18 modules: GeneralCK/Certificates/E8TAxisZero0039Root, GeneralCK/Certificates/E8TAxisZero0040Root, GeneralCK/Certificates/E8TAxisZero0041Root, GeneralCK/Certificates/E8TAxisZero0042Root, GeneralCK/Certificates/E8TAxisZero0043Root, GeneralCK/Certificates/E8TAxisZero0044Root, GeneralCK/Certificates/E8TAxisZero0045Root, GeneralCK/Certificates/E8TAxisZero0046Root, GeneralCK/Certificates/E8TAxisZero0047Root, GeneralCK/Certificates/E8TAxisZero0048Root, GeneralCK/Certificates/E8TAxisZero0049Root, GeneralCK/Certificates/E8TAxisZero0050Root, GeneralCK/Certificates/E8TAxisZero0051Root, GeneralCK/Certificates/E8TAxisZero0052Root, GeneralCK/Certificates/E8TAxisZero0053Root, GeneralCK/Certificates/E8TAxisZero0054Root, GeneralCK/Certificates/E8TAxisZero0055Root, GeneralCK/Certificates/E8TAxisZero0056Root).lean)

import Definitions.hex_bc.hex_9d.Def_CK_GeneralCK_Certificates_E8TAxisZero0038Certified__19
import Definitions.hex_44.hex_7a.Def_CK_GeneralCK_Certificates_E8TAxisGeneratedGeometry

-- ===== source module GeneralCK.Certificates.E8TAxisZero0038Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0038Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(7 / 4 : ℚ), (29 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[229]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0038Certified.positiveAt
  norm_num [E8TAxisZero0038Geometry.rectangle, Rect.Covers, E8TAxisZero0038Geometry.sLower,
    E8TAxisZero0038Geometry.sUpper, E8TAxisZero0038Geometry.tLower, E8TAxisZero0038Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0038Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0039Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0039Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(27 / 16 : ℚ), (7 / 4 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[221]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0039Certified.positiveAt
  norm_num [E8TAxisZero0039Geometry.rectangle, Rect.Covers, E8TAxisZero0039Geometry.sLower,
    E8TAxisZero0039Geometry.sUpper, E8TAxisZero0039Geometry.tLower, E8TAxisZero0039Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0039Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0040Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0040Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(13 / 8 : ℚ), (27 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[213]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0040Certified.positiveAt
  norm_num [E8TAxisZero0040Geometry.rectangle, Rect.Covers, E8TAxisZero0040Geometry.sLower,
    E8TAxisZero0040Geometry.sUpper, E8TAxisZero0040Geometry.tLower, E8TAxisZero0040Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0040Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0041Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0041Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(25 / 16 : ℚ), (13 / 8 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[205]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0041Certified.positiveAt
  norm_num [E8TAxisZero0041Geometry.rectangle, Rect.Covers, E8TAxisZero0041Geometry.sLower,
    E8TAxisZero0041Geometry.sUpper, E8TAxisZero0041Geometry.tLower, E8TAxisZero0041Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0041Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0042Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0042Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(3 / 2 : ℚ), (25 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[197]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0042Certified.positiveAt
  norm_num [E8TAxisZero0042Geometry.rectangle, Rect.Covers, E8TAxisZero0042Geometry.sLower,
    E8TAxisZero0042Geometry.sUpper, E8TAxisZero0042Geometry.tLower, E8TAxisZero0042Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0042Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0043Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0043Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(23 / 16 : ℚ), (3 / 2 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[189]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0043Certified.positiveAt
  norm_num [E8TAxisZero0043Geometry.rectangle, Rect.Covers, E8TAxisZero0043Geometry.sLower,
    E8TAxisZero0043Geometry.sUpper, E8TAxisZero0043Geometry.tLower, E8TAxisZero0043Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0043Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0044Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0044Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(11 / 8 : ℚ), (23 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[181]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0044Certified.positiveAt
  norm_num [E8TAxisZero0044Geometry.rectangle, Rect.Covers, E8TAxisZero0044Geometry.sLower,
    E8TAxisZero0044Geometry.sUpper, E8TAxisZero0044Geometry.tLower, E8TAxisZero0044Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0044Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0045Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0045Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(21 / 16 : ℚ), (11 / 8 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[173]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0045Certified.positiveAt
  norm_num [E8TAxisZero0045Geometry.rectangle, Rect.Covers, E8TAxisZero0045Geometry.sLower,
    E8TAxisZero0045Geometry.sUpper, E8TAxisZero0045Geometry.tLower, E8TAxisZero0045Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0045Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0046Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0046Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(5 / 4 : ℚ), (21 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[165]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0046Certified.positiveAt
  norm_num [E8TAxisZero0046Geometry.rectangle, Rect.Covers, E8TAxisZero0046Geometry.sLower,
    E8TAxisZero0046Geometry.sUpper, E8TAxisZero0046Geometry.tLower, E8TAxisZero0046Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0046Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0047Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0047Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(19 / 16 : ℚ), (5 / 4 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[157]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0047Certified.positiveAt
  norm_num [E8TAxisZero0047Geometry.rectangle, Rect.Covers, E8TAxisZero0047Geometry.sLower,
    E8TAxisZero0047Geometry.sUpper, E8TAxisZero0047Geometry.tLower, E8TAxisZero0047Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0047Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0048Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0048Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(9 / 8 : ℚ), (19 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[149]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0048Certified.positiveAt
  norm_num [E8TAxisZero0048Geometry.rectangle, Rect.Covers, E8TAxisZero0048Geometry.sLower,
    E8TAxisZero0048Geometry.sUpper, E8TAxisZero0048Geometry.tLower, E8TAxisZero0048Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0048Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0049Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0049Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(17 / 16 : ℚ), (9 / 8 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[141]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0049Certified.positiveAt
  norm_num [E8TAxisZero0049Geometry.rectangle, Rect.Covers, E8TAxisZero0049Geometry.sLower,
    E8TAxisZero0049Geometry.sUpper, E8TAxisZero0049Geometry.tLower, E8TAxisZero0049Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0049Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0050Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0050Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(1 / 1 : ℚ), (17 / 16 : ℚ), (0 / 1 : ℚ), (24999999999999999999999999999999999999999999999999999999997261873277741 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[133]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0050Certified.positiveAt
  norm_num [E8TAxisZero0050Geometry.rectangle, Rect.Covers, E8TAxisZero0050Geometry.sLower,
    E8TAxisZero0050Geometry.sUpper, E8TAxisZero0050Geometry.tLower, E8TAxisZero0050Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0050Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0051Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0051Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(15570312500000000000000000000000000000000000000000000000000637236764453 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (63 / 20 : ℚ), (0 / 1 : ℚ), (12499999999999999999999999999999999999999999999999999999998630936638871 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[757]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0051Certified.positiveAt
  norm_num [E8TAxisZero0051Geometry.rectangle, Rect.Covers, E8TAxisZero0051Geometry.sLower,
    E8TAxisZero0051Geometry.sUpper, E8TAxisZero0051Geometry.tLower, E8TAxisZero0051Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0051Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0052Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0052Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(197 / 64 : ℚ), (15570312500000000000000000000000000000000000000000000000000637236764453 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (0 / 1 : ℚ), (12499999999999999999999999999999999999999999999999999999998630936638871 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[741]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0052Certified.positiveAt
  norm_num [E8TAxisZero0052Geometry.rectangle, Rect.Covers, E8TAxisZero0052Geometry.sLower,
    E8TAxisZero0052Geometry.sUpper, E8TAxisZero0052Geometry.tLower, E8TAxisZero0052Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0052Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0053Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0053Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(3802734375000000000000000000000000000000000000000000000000637236764453 / 1250000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (197 / 64 : ℚ), (0 / 1 : ℚ), (12499999999999999999999999999999999999999999999999999999998630936638871 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[725]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0053Certified.positiveAt
  norm_num [E8TAxisZero0053Geometry.rectangle, Rect.Covers, E8TAxisZero0053Geometry.sLower,
    E8TAxisZero0053Geometry.sUpper, E8TAxisZero0053Geometry.tLower, E8TAxisZero0053Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0053Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0054Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0054Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(15031250000000000000000000000000000000000000000000000000001911710293359 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (3802734375000000000000000000000000000000000000000000000000637236764453 / 1250000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (0 / 1 : ℚ), (12499999999999999999999999999999999999999999999999999999998630936638871 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[709]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0054Certified.positiveAt
  norm_num [E8TAxisZero0054Geometry.rectangle, Rect.Covers, E8TAxisZero0054Geometry.sLower,
    E8TAxisZero0054Geometry.sUpper, E8TAxisZero0054Geometry.tLower, E8TAxisZero0054Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0054Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0055Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0055Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(7425781250000000000000000000000000000000000000000000000000637236764453 / 2500000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (15031250000000000000000000000000000000000000000000000000001911710293359 / 5000000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (0 / 1 : ℚ), (12499999999999999999999999999999999999999999999999999999998630936638871 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[693]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0055Certified.positiveAt
  norm_num [E8TAxisZero0055Geometry.rectangle, Rect.Covers, E8TAxisZero0055Geometry.sLower,
    E8TAxisZero0055Geometry.sUpper, E8TAxisZero0055Geometry.tLower, E8TAxisZero0055Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0055Root

end

-- ===== source module GeneralCK.Certificates.E8TAxisZero0056Root =====
section
namespace GeneralCK.Certificates.E8TAxisZero0056Root
open GeneralCK Set E8TAxisPartitionKernel E8TAxisGeneratedGeometry
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def rationalRectangle : RatRect := ⟨(7335937500000000000000000000000000000000000000000000000001911710293359 / 2500000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (7425781250000000000000000000000000000000000000000000000000637236764453 / 2500000000000000000000000000000000000000000000000000000000000000000000 : ℚ), (0 / 1 : ℚ), (12499999999999999999999999999999999999999999999999999999998630936638871 / 10000000000000000000000000000000000000000000000000000000000000000000000000 : ℚ)⟩
theorem historical_index_checked : cells[677]? =
    some rationalRectangle := by decide +kernel
noncomputable def rectangle : Rect :=
  ⟨rationalRectangle.s0, rationalRectangle.s1, rationalRectangle.t0, rationalRectangle.t1⟩

theorem positiveAt {s t : ℝ} (h : rectangle.Covers s t) : 0 < e8RegularDeltaT s t := by
  rcases h with ⟨hs0, hs1, ht0, ht1⟩
  norm_num [rectangle, rationalRectangle] at hs0 hs1 ht0 ht1
  apply E8TAxisZero0056Certified.positiveAt
  norm_num [E8TAxisZero0056Geometry.rectangle, Rect.Covers, E8TAxisZero0056Geometry.sLower,
    E8TAxisZero0056Geometry.sUpper, E8TAxisZero0056Geometry.tLower, E8TAxisZero0056Geometry.tUpper] at *
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem cellPositive : CellPositive rectangle := by
  intro s t _ h
  exact positiveAt h

theorem zeroEdge_positive {s : ℝ}
    (hs : s ∈ Icc rectangle.s0 rectangle.s1) : 0 < e8RegularDeltaT s 0 := by
  apply positiveAt
  refine ⟨hs.1, hs.2, ?_, ?_⟩ <;> norm_num [rectangle, rationalRectangle]

#print axioms historical_index_checked
#print axioms positiveAt
#print axioms cellPositive
#print axioms zeroEdge_positive
end GeneralCK.Certificates.E8TAxisZero0056Root

end


