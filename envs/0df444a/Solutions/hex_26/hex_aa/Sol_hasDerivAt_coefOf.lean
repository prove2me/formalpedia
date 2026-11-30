-- Prove2me | solution 1 for hasDerivAt_coefOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:24:50.686551+00:00
-- url     : https://prove2.me/submissions/6a2a5ccf-1ac6-42bd-8cca-5fed9ffe1bf4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => coefOf k (f y)) (coefOf k f') x := by
  have hre : HasDerivAt (fun y => ((f y).re : ℂ)) (f'.re : ℂ) x := by
    have := (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.comp_hasDerivAt x hf
    convert! this using 1
  have him : HasDerivAt (fun y => ((f y).im : ℂ)) (f'.im : ℂ) x := by
    have := (Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp_hasDerivAt x hf
    convert! this using 1
  exact (hre.smul_const (opX k)).add (him.smul_const (opY k))
