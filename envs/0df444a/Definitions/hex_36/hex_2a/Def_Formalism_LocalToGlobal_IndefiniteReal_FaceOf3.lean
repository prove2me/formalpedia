-- Prove2me | Definitions.hex_36.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_FaceOf3
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FaceOf3
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:51:11.376523+00:00
-- url     : https://prove2.me/theorems/362a7dec-d21a-5080-91cd-a0d565bfd8eb
-- title:
--   Face Of3
-- statement:
--   Definitions and structural lemmas for Face Of3, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FaceOf3.lean

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
def faceOf3 (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
    (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs))
    (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3) : DefSub A3.fam3.amb3 → DefFace A3.fam3.base3 :=
  fun Zs => ⟨A3.side3 P0 ψ0 Zs, A3.side3 P1 ψ1 Zs, Dc Zs, Sp Zs, Zsc Zs⟩
def crdOf3 (A3 : FamIn3 K G Pl0 I0 Ty T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
    (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs))
    (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3) : Crd A3.fam3.amb3 (faceOf3 A3 P0 ψ0 P1 ψ1 Dc Sp Zsc) where
  toR Zs b t := match b with
    | false => (A3.A.fam.R t).toF (A3.A.fam.lvl P0 ψ0) (Zs.Z t)
    | true => (A3.A.fam.R t).toF (A3.A.fam.lvl P1 ψ1) (Zs.Z t)
  toL Zs b j t := match b with
    | false => (A3.A.fam.L j t).toF (A3.A.fam.lvlA P0 ψ0) (Zs.Zl j t)
    | true => (A3.A.fam.L j t).toF (A3.A.fam.lvlA P1 ψ1) (Zs.Zl j t)
end Formalism.IndefR.Cx


