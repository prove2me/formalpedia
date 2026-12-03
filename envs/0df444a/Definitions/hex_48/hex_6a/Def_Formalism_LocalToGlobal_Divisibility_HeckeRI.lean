-- Prove2me | Definitions.hex_48.hex_6a.Def_Formalism_LocalToGlobal_Divisibility_HeckeRI
-- name    : Formalism_LocalToGlobal_Divisibility_HeckeRI
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T07:49:45.968943+00:00
-- url     : https://prove2.me/theorems/486a16e3-5732-52d7-83e2-fede17ab6493
-- title:
--   Hecke RI
-- statement:
--   Definitions and structural lemmas for Hecke RI, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/HeckeRI.lean

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
section Dat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
structure FamIn3 (K : Type) [Field K] [NumberField K] [StarRing K] (G : Type) [Group G] [Fintype G]
    (Pl0 I0 Ty T : Type) (m : ℕ) where

  A : FamIn K G Pl0 T m

  okI : T → Set I0

  heckeRI : ∀ τ, okI τ × Ty → Module.End K (A.MtildeCSD τ).Forms

  heckeLI : ∀ j τ, okI τ × Ty → Module.End K (A.MtCSD j τ).Forms

  trI : Fin m → (I0 × Ty → K) → I0 × Ty → K
namespace FamIn3
variable {I0 Ty T : Type} {m : ℕ} (A3 : FamIn3 K G Pl0 I0 Ty T m)
def rowI (τ : T) : InertDat3 (A3.A.fam.R τ) I0 Ty where
  PlI := A3.okI τ
  plI := Subtype.val
  opI := A3.heckeRI τ
def liftI (j : Fin m) (τ : T) : InertDat3 (A3.A.fam.L j τ) I0 Ty where
  PlI := A3.okI τ
  plI := Subtype.val
  opI := A3.heckeLI j τ
def fam3 : DefFam3 K G Pl0 I0 Ty T (Fin m) where
  F := A3.A.fam
  RI := A3.rowI
  LI := A3.liftI
  trI := A3.trI
def side3 (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub A3.fam3.amb3) : DefSide A3.fam3.base3 := A3.fam3.side3 P ψ Zs
end FamIn3
def FamIn.triv3 {T : Type} {m : ℕ} (A : FamIn K G Pl0 T m) : FamIn3 K G Pl0 PEmpty Unit T m where
  A := A
  okI _ := ∅
  heckeRI _ _ := 1
  heckeLI _ _ _ := 1
  trI _ e := e
end Dat
end Formalism.L2.DIV


