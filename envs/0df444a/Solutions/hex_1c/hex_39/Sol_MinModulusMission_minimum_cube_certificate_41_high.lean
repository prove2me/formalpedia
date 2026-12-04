-- Prove2me | solution 1 for MinModulusMission.minimum_cube_certificate_41_high
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-10-16T11:10:57.876985+00:00
-- url     : https://prove2.me/submissions/665d584a-fdf4-4635-a8cc-8f0a8b39d3a1

import Definitions.hex_1d.hex_e0.Def_MinModulusFiniteCubeCertificate
namespace MinimumCubeFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem part41_high_16 : cert 41 16 = true := by decide +kernel
theorem part41_high_17 : cert 41 17 = true := by decide +kernel
theorem part41_high_18 : cert 41 18 = true := by decide +kernel
theorem part41_high_19 : cert 41 19 = true := by decide +kernel
theorem part41_high_20 : cert 41 20 = true := by decide +kernel
theorem part41_high_21 : cert 41 21 = true := by decide +kernel
theorem part41_high_22 : cert 41 22 = true := by decide +kernel
theorem part41_high_23 : cert 41 23 = true := by decide +kernel
theorem part41_high_24 : cert 41 24 = true := by decide +kernel
theorem part41_high_25 : cert 41 25 = true := by decide +kernel
theorem part41_high_26 : cert 41 26 = true := by decide +kernel
theorem part41_high_27 : cert 41 27 = true := by decide +kernel
theorem part41_high_28 : cert 41 28 = true := by decide +kernel
theorem part41_high_29 : cert 41 29 = true := by decide +kernel
theorem part41_high_30 : cert 41 30 = true := by decide +kernel
theorem part41_high_31 : cert 41 31 = true := by decide +kernel
theorem part41_high_32 : cert 41 32 = true := by decide +kernel
theorem part41_high_33 : cert 41 33 = true := by decide +kernel
theorem part41_high_34 : cert 41 34 = true := by decide +kernel
theorem part41_high_35 : cert 41 35 = true := by decide +kernel
theorem part41_high_36 : cert 41 36 = true := by decide +kernel
theorem part41_high_37 : cert 41 37 = true := by decide +kernel
theorem part41_high_38 : cert 41 38 = true := by decide +kernel
theorem part41_high_39 : cert 41 39 = true := by decide +kernel
theorem part41_high_40 : cert 41 40 = true := by decide +kernel
theorem slice41_high (b : ℕ) (hlo : 16 ≤ b) (hhi : b < 41) : MinimumCubeFinite.cert 41 b = true := by
  interval_cases b
  · exact part41_high_16
  · exact part41_high_17
  · exact part41_high_18
  · exact part41_high_19
  · exact part41_high_20
  · exact part41_high_21
  · exact part41_high_22
  · exact part41_high_23
  · exact part41_high_24
  · exact part41_high_25
  · exact part41_high_26
  · exact part41_high_27
  · exact part41_high_28
  · exact part41_high_29
  · exact part41_high_30
  · exact part41_high_31
  · exact part41_high_32
  · exact part41_high_33
  · exact part41_high_34
  · exact part41_high_35
  · exact part41_high_36
  · exact part41_high_37
  · exact part41_high_38
  · exact part41_high_39
  · exact part41_high_40
#print axioms slice41_high
end MinimumCubeFinite

theorem solution (b : ℕ) (hlo : 16 ≤ b) (hhi : b < 41) : MinimumCubeFinite.cert 41 b = true := by
  exact MinimumCubeFinite.slice41_high b hlo hhi

#print axioms solution
