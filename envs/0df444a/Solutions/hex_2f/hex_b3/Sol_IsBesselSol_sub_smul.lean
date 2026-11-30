-- Prove2me | solution 1 for IsBesselSol.sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:44.261269+00:00
-- url     : https://prove2.me/submissions/63ec1740-716f-45ad-9813-b889dad8c954

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology
namespace IsBesselSol
theorem _root_.solution {k : ℝ} {n : ℤ} {R : ℝ} {f f' g g' : ℝ → ℂ}
    (hf : IsBesselSol k n R f f') (hg : IsBesselSol k n R g g') (c : ℂ) :
    IsBesselSol k n R (fun ρ => f ρ - c * g ρ) (fun ρ => f' ρ - c * g' ρ) := by
  intro ρ hρ
  obtain ⟨h1, h2⟩ := hf ρ hρ
  obtain ⟨h3, h4⟩ := hg ρ hρ
  refine ⟨h1.sub (h3.const_mul c), ?_⟩
  refine (fun {f d₁ d₂ x} (e : d₁ = d₂) (h : HasDerivAt f d₂ x) =>
    (by subst e; exact h : HasDerivAt f d₁ x)) ?_ (h2.sub (h4.const_mul c))
  ring
end IsBesselSol
