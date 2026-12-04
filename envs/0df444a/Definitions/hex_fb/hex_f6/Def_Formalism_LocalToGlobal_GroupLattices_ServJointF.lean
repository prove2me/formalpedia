-- Prove2me | Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
-- name    : Formalism_LocalToGlobal_GroupLattices_ServJointF
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:32:05.505828+00:00
-- url     : https://prove2.me/theorems/fbf672cb-2e84-507c-94a5-23d0a4af0391
-- title:
--   Serv Joint F
-- statement:
--   Definitions and structural lemmas for Serv Joint F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_14.hex_d7.Thm_Formalism_IncomingBounds_Cay_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
namespace Formalism.L2.G.ServJointF
open Formalism.L2.G.ServJoint
structure ColBrF (D : D7) : Type 1 where

  Bs : DefBase D.what₂.LL

  Df1 : DefSide Bs

  Dc : DefCols Df1

  wU : D.what₂.Word → Dc.Mem

  eNu : ∀ u, (Fin (Dc.a (wU u)) → D.what₂.LL) → (D.div.Nu u).V

  tup : Bs.Tup → D.what₂.Tup

  eV : ∀ t, (Fin (Df1.nV t) → D.what₂.LL) → D.what₂.Amb (tup t)

  tz : HeightOneSpectrum (𝓞 D.what₂.LL) → Bs.Tup
structure ColBrF.Tied {D : D7} (B : ColBrF D) : Prop where

  mu : ∀ w : D.what₂.places.Pl, D.what₂.muAt w = B.tup (B.tz (D.plEq w))

  v0 : ∀ t, ∀ F ∈ B.Df1.Mt t, B.eV t F ∈ D.what₂.V0 (B.tup t)

  gen : ∀ t, ∀ F ∈ B.Df1.Mt t, ∃ c : D.what₂.Amb (B.tup t) → 𝓞 D.what₂.LL,
    B.eV t F = ∑ v ∈ (D.what₂.Mtilde (B.tup t)).gen, D.what₂.embLL (c v : D.what₂.LL) • v

  dcPt : ∀ (u : D.what₂.Word) (t : B.Bs.Tup) (x : Fin (B.Dc.a (B.wU u)) → D.what₂.LL) (F : Fin (B.Df1.nV t) → D.what₂.LL),
    D.what₂.embLL (B.Dc.Pt (B.wU u) t x F) = D.what₂.perCol u (B.tup t) (D.jN u (B.eNu u x)) (B.eV t F)
def ColBr.toF {D : D7} (B : ColBr D) : ColBrF D where
  Bs := B.A.fam.base
  Df1 := B.A.side B.Ps B.ψs B.Zs
  Dc := B.Dc
  wU := B.I.wU
  eNu := fun u x => B.I.eNu u x
  tup := B.I.tup
  eV := fun t F => B.I.jA t ((rV0 D B.A B.Ps B.ψs t).mulVec F)
  tz := B.S1.μ
end Formalism.L2.G.ServJointF
end


