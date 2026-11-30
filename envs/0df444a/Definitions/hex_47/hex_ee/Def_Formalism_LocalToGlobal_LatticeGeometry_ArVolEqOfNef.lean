-- Prove2me | Definitions.hex_47.hex_ee.Def_Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
-- name    : Formalism_LocalToGlobal_LatticeGeometry_ArVolEqOfNef
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:52:58.493643+00:00
-- url     : https://prove2.me/theorems/47eef2a5-116e-5218-b5b7-f27c4d8c0203
-- title:
--   Ar Vol Eq Of Nef
-- statement:
--   Definitions and structural lemmas for Ar Vol Eq Of Nef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ArVolEqOfNef.lean

import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Geo
variable {D : D7}
structure AlgPkg (G : DV.Geo D.what₂.LL) (Tau : Type) [Fintype Tau] (N : ℕ) (Comp : Type) [Fintype Comp] where

  Yv : Comp → G.Var

  Ybd : ∀ c, G.Cl (Yv c)

  bd : ∀ c, G.Dv (Yv c)
  bd_supp : ∀ c, G.supp (Yv c) (bd c) = Ybd c

  Lw : ∀ c, (Tau → Fin N → ℤ) →+ G.Dv (Yv c)

  dim_eq : ∀ c, G.dim (Yv c) = Formalism.DegreeFormula.dimFl Tau N

  degA : ∀ c, G.Adl (Yv c) → ℝ

  degA_ofW : ∀ c (Δ : G.Dv (Yv c)) (W : HLat D.what₂.LL) (ι : W.V →ₗ[D.what₂.LL] G.Fn (Yv c)),
    degA c (G.ofW (Yv c) Δ W ι) = (G.inter (Yv c) (fun _ => Δ) : ℝ)

  degA_twist : ∀ c Lb ci cf, degA c (G.twist (Yv c) Lb ci cf) = degA c Lb

  semipos : (∀ c, G.Adl (Yv c)) → Prop
  nefFib : (∀ c, G.Adl (Yv c)) → Prop

  Mbar : ℝ → (Tau → Fin N → ℝ) → ℚ → ∀ c, G.Adl (Yv c)
namespace AlgPkg
variable {G : DV.Geo D.what₂.LL} {Tau : Type} [Fintype Tau] {N : ℕ} {Comp : Type} [Fintype Comp]
  (A : AlgPkg G Tau N Comp)
def ALB : Type := ∀ c, G.Adl (A.Yv c)
def arSelfC (L : A.ALB) (c : Comp) : ℝ := G.arTop (A.Yv c) (L c)
def geoC (L : A.ALB) (c : Comp) : ℝ := A.degA c (L c)
def arVol (L : A.ALB) : ℝ := ∑ c, G.arVol (A.Yv c) (L c)
def arNef (L : A.ALB) : Prop := ∀ c, G.nefA (A.Yv c) (L c)
end AlgPkg
end Formalism.L2.Geo


