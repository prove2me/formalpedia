-- Prove2me | solution 1 for Arm64Ct.lowEq_symm
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:45:25.076239+00:00
-- url     : https://prove2.me/submissions/f6cc10dc-cab0-49eb-a794-68fe074e8a28

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part A of the Arm64Ct proof library: steps, runs, traces, low equivalence. -/

namespace Arm64Ct.PartA

open Arm64 Arm64Ct

/-! ## 1. Steps, runs and traces -/

/-! ## 2. Low equivalence -/

theorem lowEq_symm {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) : LowEq S s₂ s₁ := by
  obtain ⟨a, b, c, d, e, f, g, h8, h9, h10, h11, h12, h13, h14,
    o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := h
  exact ⟨fun i hi => (a i hi).symm, fun i hi => (b i hi).symm, fun i hi => (c i hi).symm,
    fun hi => (d hi).symm, fun x => (e x).symm, fun x => (f x).symm, fun x hx => (g x hx).symm,
    h8.symm, h9.symm, h10.symm, h11.symm, h12.symm, h13.symm, h14.symm,
    o1.symm, o2.symm, o3.symm, o4.symm, o5.symm, o6.symm, o7.symm, o8.symm, o9.symm, o10.symm,
    o11.symm⟩

end Arm64Ct.PartA

end
end

section
section
namespace Arm64Ct.DevA

theorem lowEq_symm_dev : type_of% @Arm64Ct.PartA.lowEq_symm := @Arm64Ct.PartA.lowEq_symm

end Arm64Ct.DevA

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) : LowEq S s₂ s₁ := by
  apply Arm64Ct.DevA.lowEq_symm_dev <;> assumption

end
