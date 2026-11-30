-- Prove2me | Definitions.hex_52.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGen
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_TieGen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:34:34.25688+00:00
-- url     : https://prove2.me/theorems/523073a8-0dd9-59b7-bdd3-3fccdba562a5
-- title:
--   Tie Gen
-- statement:
--   Definitions and structural lemmas for Tie Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/TieGen.lean

import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
def PtIs (yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))) (Z : Comp Xo c)
    (y : FrPt Xo c (CAt σ)) (P : Om Z →+* ℂ) : Prop :=
  ∃ (φ : CAt (sgOf P) →ₐ[c.F] CAt σ) (y' : FrPt Xo c (CAt σ)) (t : Ix Dw → (CAt σ)ˣ),
    (∀ z, toC (φ z) = toC z) ∧ FrMap φ (yP Z P) y' ∧ FrBor t y y'
def genU (U : Unf Xo c σ r) (yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))) (k : U.Comp)
    (Z : Comp Xo c) : Set (Frame (U.X k).Ψ r) :=
  {x | ∃ P ∈ PT (Ω := Om Z) σ, ∃ hx : x ∈ (U.X k).dom, PtIs yP Z (U.un k ⟨x, hx⟩) P}
open Classical in

def ptU (U : Unf Xo c σ r) (yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))) (k : U.Comp)
    (Z : Comp Xo c) (hne : Nonempty (Om Z →+* ℂ)) (x : Frame (U.X k).Ψ r) : Om Z →+* ℂ :=
  if h : x ∈ genU U yP k Z then h.choose else hne.some
section
variable (U : Unf Xo c σ r) (yP : ∀ Z : Comp Xo c, ∀ P : Om Z →+* ℂ, FrPt Xo c (CAt (sgOf P))) (k : U.Comp)
  (Z : Comp Xo c) (hne : Nonempty (Om Z →+* ℂ))
end
end Formalism.L2.Pj


