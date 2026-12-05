-- Prove2me | solution 1 for GlobalTheory.GalNarrowT.EverywhereGood.rc_algNorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:53:52.091556+00:00
-- url     : https://prove2.me/submissions/21e4af37-d365-4235-a5f7-c18c3a8776ec

import Mathlib
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrow7
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_cd.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrowT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalNarrowT
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime] {a : ℕ}
  [IsAlgClosure E Ω] [IsCMField E]
theorem solution {π : CuspSub E a} (hπ : EverywhereGood π) {w : HeightOneSpectrum (𝓞 E)}
    {A : ValuationSubring Ω} {h : IsPlaceOver A w} {rc rc' : IrrGL (w.adicCompletion E) → WD h}
    (hrc : UpperTheory.Zero.LLC.IsRecT h rc) (hrc' : UpperTheory.Zero.LLC.IsRecT h rc')
    (e : ∀ x, UpperTheory.Zero.LLC.Good x → rc x = rc' x) {σ : SmIrr (GL (Fin a) (w.adicCompletion E))} (hσ : π.IsLocComp w σ) :
    rc (algNorm σ) = rc' (algNorm σ) := by
  obtain ⟨_, _, L⟩ := hrc
  obtain ⟨_, _, L'⟩ := hrc'
  rw [algNorm, L.nu, L'.nu, e _ (hπ w σ hσ)]
