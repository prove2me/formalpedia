-- Prove2me | Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:08.670761+00:00
-- url     : https://prove2.me/theorems/fa5dcbc1-e112-57d2-aadd-6596181e2384
-- title:
--   PFin Conv
-- statement:
--   Definitions and structural lemmas for PFin Conv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PFinConv.lean

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
namespace PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
namespace FinConv
def cv {H : Type} [Group H] (K : Subgroup H) (u₁ u₂ : H → ℂ) (m : H) : ℂ := hint K fun z => u₁ z * u₂ (z⁻¹ * m)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
def sf {S : Set (Pl E)} (φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ) : ∀ i : Slot S, GLw a i.pl × GLw b i.pl → ℂ
  | .inl w => φ₁ w.1
  | .inr w => φ₂ w.1
def slL {S : Set (Pl E)} (L₁ L₂ : ∀ w : Pl E, Subgroup (GLw a w × GLw b w)) :
    ∀ i : Slot S, Subgroup (GLw a i.pl × GLw b i.pl)
  | .inl w => L₁ w.1
  | .inr w => L₂ w.1
def pc {S : Set (Pl E)} (hmul : ∀ (i : Slot S) (x y : Gf E a b), i.cp a b (x * y) = i.cp a b x * i.cp a b y)
    (i : Slot S) : Gf E a b →* GLw a i.pl × GLw b i.pl := MonoidHom.mk' (i.cp a b) (hmul i)
def levelSub {S : Set (Pl E)} (hmul : ∀ (i : Slot S) (x y : Gf E a b), i.cp a b (x * y) = i.cp a b x * i.cp a b y)
    (L : ∀ i : Slot S, Subgroup (GLw a i.pl × GLw b i.pl)) : Subgroup (Gf E a b) :=
  ⨅ i, (L i).comap (pc hmul i)
def cset {S : Set (Pl E)} (φ₁ φ₂ : ∀ w : Pl E, GLw a w × GLw b w → ℂ) (i : Slot S) : Set (GLw a i.pl × GLw b i.pl) :=
  if sf φ₁ φ₂ i = (K2 a b i.pl : Set (GLw a i.pl × GLw b i.pl)).indicator 1 then (K2 a b i.pl : Set _)
  else tsupport (sf φ₁ φ₂ i)
end FinConv
end PositivityTheory.Rg.BcB.F


