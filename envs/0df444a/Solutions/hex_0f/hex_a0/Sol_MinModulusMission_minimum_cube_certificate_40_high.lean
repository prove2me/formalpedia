-- Prove2me | solution 1 for MinModulusMission.minimum_cube_certificate_40_high
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:10:55.794125+00:00
-- url     : https://prove2.me/submissions/f601b7b1-d5fc-4ea4-9371-13bf194eade6

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
namespace MinimumCubeFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part40_high_16 : cert 40 16 = true := by decide +kernel
theorem part40_high_17 : cert 40 17 = true := by decide +kernel
theorem part40_high_18 : cert 40 18 = true := by decide +kernel
theorem part40_high_19 : cert 40 19 = true := by decide +kernel
theorem part40_high_20 : cert 40 20 = true := by decide +kernel
theorem part40_high_21 : cert 40 21 = true := by decide +kernel
theorem part40_high_22 : cert 40 22 = true := by decide +kernel
theorem part40_high_23 : cert 40 23 = true := by decide +kernel
theorem part40_high_24 : cert 40 24 = true := by decide +kernel
theorem part40_high_25 : cert 40 25 = true := by decide +kernel
theorem part40_high_26 : cert 40 26 = true := by decide +kernel
theorem part40_high_27 : cert 40 27 = true := by decide +kernel
theorem part40_high_28 : cert 40 28 = true := by decide +kernel
theorem part40_high_29 : cert 40 29 = true := by decide +kernel
theorem part40_high_30 : cert 40 30 = true := by decide +kernel
theorem part40_high_31 : cert 40 31 = true := by decide +kernel
theorem part40_high_32 : cert 40 32 = true := by decide +kernel
theorem part40_high_33 : cert 40 33 = true := by decide +kernel
theorem part40_high_34 : cert 40 34 = true := by decide +kernel
theorem part40_high_35 : cert 40 35 = true := by decide +kernel
theorem part40_high_36 : cert 40 36 = true := by decide +kernel
theorem part40_high_37 : cert 40 37 = true := by decide +kernel
theorem part40_high_38 : cert 40 38 = true := by decide +kernel
theorem part40_high_39 : cert 40 39 = true := by decide +kernel
theorem slice40_high (b : ℕ) (hlo : 16 ≤ b) (hhi : b < 40) : MinimumCubeFinite.cert 40 b = true := by
  interval_cases b
  · exact part40_high_16
  · exact part40_high_17
  · exact part40_high_18
  · exact part40_high_19
  · exact part40_high_20
  · exact part40_high_21
  · exact part40_high_22
  · exact part40_high_23
  · exact part40_high_24
  · exact part40_high_25
  · exact part40_high_26
  · exact part40_high_27
  · exact part40_high_28
  · exact part40_high_29
  · exact part40_high_30
  · exact part40_high_31
  · exact part40_high_32
  · exact part40_high_33
  · exact part40_high_34
  · exact part40_high_35
  · exact part40_high_36
  · exact part40_high_37
  · exact part40_high_38
  · exact part40_high_39
#print axioms slice40_high
end MinimumCubeFinite

theorem solution (b : ℕ) (hlo : 16 ≤ b) (hhi : b < 40) : MinimumCubeFinite.cert 40 b = true := by
  exact MinimumCubeFinite.slice40_high b hlo hhi

#print axioms solution
