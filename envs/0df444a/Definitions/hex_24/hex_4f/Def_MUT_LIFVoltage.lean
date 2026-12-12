-- Prove2me | Definitions.hex_24.hex_4f.Def_MUT_LIFVoltage
-- name    : MUT_LIFVoltage
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:50:13.246816+00:00
-- url     : https://prove2.me/theorems/244f1ada-ef2d-5ef8-8d98-8d5466c4028d
-- title:
--   Subthreshold voltage for a constant-drive leaky integrator
-- statement:
--   For real parameters τ, equilibrium, initial and t, define v(t)=equilibrium+(initial−equilibrium)exp(−t/τ). The definition is total in Lean, including τ=0; the spiking theorem separately requires τ>0, initial<threshold<equilibrium and time t≥0. It describes one continuous segment before a reset.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), D05, requirement to instantiate an event model. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU ; pinned source: https://github.com/yasufumi-nakata/Neuroscience-unresolved-issues/tree/88f39788c3f49fd7b65205a6afa00a246db5a9ed/theory/mind-uploading-problem-book . The exact selected mathematical formulation and its restrictions are reproduced in the proposal. Standard model: Gerstner et al., Neuronal Dynamics (2014), Chapter 1.3, https://neuronaldynamics.epfl.ch/online/Ch1.S3.html

import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section

namespace MindUploadingTheory

def lifVoltage (τ equilibrium initial t : ℝ) : ℝ :=
  equilibrium + (initial - equilibrium) * Real.exp (-t / τ)

end MindUploadingTheory


