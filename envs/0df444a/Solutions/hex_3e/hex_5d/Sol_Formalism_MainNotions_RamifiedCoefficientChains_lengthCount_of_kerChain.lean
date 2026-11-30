-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.lengthCount_of_kerChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:59:09.456288+00:00
-- url     : https://prove2.me/submissions/53c7124a-1506-4d4e-92fa-5a8f14bddb85

import Mathlib
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_61.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalTheoryWindows
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Theorems.hex_4f.hex_39.Thm_Formalism_MainNotions_RamifiedCoefficientChains_gen_step_of_ker
import Theorems.hex_f0.hex_2c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_len_step_of_ker
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution [IsDomain O] [IsPrincipalIdealRing O] {T₁ T₂ : LocLat G Qp LL O}
    (F : LatHom T₁.L T₂.L) (FF : Type) [AddCommGroup FF] [Module O FF] [Module.Free O FF]
    [Module.Finite O FF] (g : FF →ₗ[O] ↥(latticeFiniteCocycles PD T₂.L))
    (hg : ∀ z : ↥(latticeFiniteCocycles PD T₂.L), ∃ x : FF, (z : G → T₂.V) - (g x : G → T₂.V) ∈ latticeCoboundaries T₂.L)
    (n r m : ℕ) (c : ℝ) (e : ℕ) (hr : Module.finrank O FF ≤ (n + 1) * r)
    (h : KerChain PD F g n m c e) : MassData PD F n r m c e := by
  obtain ⟨k, Fl, gen, hgc, hk, h0, hgen, hstep, hlast⟩ := h
  refine ⟨FF, inferInstance, inferInstance, inferInstance, inferInstance, g, k, Fl, gen, hg, hr, hgc, hk, h0,
    fun i hi => (hstep i hi).1, hgen, ?_, ?_, hlast⟩
  · intro i hi
    have hik : i < k := Finset.mem_range.1 (hgen hi)
    obtain ⟨-, Q, _, _, ob, hker, hG, -⟩ := hstep i hik
    obtain ⟨s, hs, hspan⟩ := hG hi
    exact gen_step_of_ker (Fl (i + 1)) (Fl i) ob hker m s hs hspan
  · intro i hik hi
    obtain ⟨-, Q, _, _, ob, hker, -, hL⟩ := hstep i hik
    obtain ⟨L, kO, hlen, hkO, hLc⟩ := hL hi
    exact ⟨L, kO, (len_step_of_ker (Fl (i + 1)) (Fl i) (preIm PD F g) ob (fun x hx => (hker x).1 hx)).trans hlen,
      hkO, hLc⟩
end Formalism.MainNotions.RamifiedCoefficientChains
