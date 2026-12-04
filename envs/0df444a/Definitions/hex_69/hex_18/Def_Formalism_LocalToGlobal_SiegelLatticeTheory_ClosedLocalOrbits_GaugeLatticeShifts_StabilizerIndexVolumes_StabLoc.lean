-- Prove2me | Definitions.hex_69.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_StabLoc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:31.05299+00:00
-- url     : https://prove2.me/theorems/69182b3b-c698-5e5b-a350-2317a43560da
-- title:
--   Stab Loc
-- statement:
--   Definitions and structural lemmas for Stab Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/StabLoc.lean

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_59.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_CntLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
section Gen
variable {K : Type*} [CommRing K] {n : ℕ}
end Gen
section ModeL
variable {E K : Type*} [Field E] [CommRing K] {r : ℕ}
def zLoc (ι : E →+* K) (cj : K →+* K) (Dd : Fin (r + 1) → K) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun a b => Dd b * cj (Dd a) * ι (Z a b)
def lL (ι : E →+* K) (cj : K →+* K) (Dd : Fin (r + 1) → K) (a : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j => cj (Dd i) * ι (a i j) * Ring.inverse (cj (Dd j))
def ρL (ι : E →+* K) (Dd : Fin (r + 1) → K) (b : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j => Ring.inverse (Dd i) * ι ((-1) ^ (r - i.val) * b i j * (-1) ^ (r - j.val)) * Dd j
end ModeL
section ModeG
variable {E F K : Type*} [Field E] [Field F] [CommRing K] [Algebra F K] {r : ℕ}
def linG (e : K ≃ₐ[F] F × F) (q : F) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun a b => e.symm ((e (Zh a b)).1 / q, -((e (Zh b a)).2 / q))
def lG (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (a b : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j => e.symm ((e (Dd i)).2 * (e (ι (a i j))).1 / (e (Dd j)).2,
    (e (ι ((-1) ^ (r - j.val) * b j i * (-1) ^ (r - i.val)))).2 * (e (Dd i)).2 / (e (Dd j)).2)
def ρG (e : K ≃ₐ[F] F × F) (ι : E →+* K) (Dd : Fin (r + 1) → K) (a b : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) K :=
  Matrix.of fun i j => e.symm ((e (ι ((-1) ^ (r - i.val) * b i j * (-1) ^ (r - j.val)))).1 * (e (Dd j)).1 / (e (Dd i)).1,
    (e (ι (a j i))).2 * (e (Dd j)).1 / (e (Dd i)).1)
end ModeG
section Record
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
def lOf (p : PlF D) (a b : MatR D) : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep :=
  match (M p).split with
  | none => lL (D.s.atP p).ιE ((M p).L.cj : (D.s.atP p).Ep →+* (D.s.atP p).Ep) (frFac δ p) a
  | some g => lG g.e (D.s.atP p).ιE (frFac δ p) a b
def ρOf (p : PlF D) (a b : MatR D) : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (D.s.atP p).Ep :=
  match (M p).split with
  | none => ρL (D.s.atP p).ιE (frFac δ p) b
  | some g => ρG g.e (D.s.atP p).ιE (frFac δ p) a b
variable (u u' : D.what₂.Word)
def cx {F K : Type*} [Field F] [CommRing K] [Algebra F K] {r : ℕ} (e : K ≃ₐ[F] F × F) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F := A.map ((RingHom.fst F F).comp (e : K →+* F × F))
def cy {F K : Type*} [Field F] [CommRing K] [Algebra F K] {r : ℕ} (e : K ≃ₐ[F] F × F) (A : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) F := A.map ((RingHom.snd F F).comp (e : K →+* F × F))
end Record
end Formalism.L2.SG.Pf.StabShape


