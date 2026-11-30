-- Prove2me | Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:48:59.07418+00:00
-- url     : https://prove2.me/theorems/bfd3a1b8-624c-5cfd-83e5-e28ec2af49e5
-- title:
--   Tied Rec
-- statement:
--   Definitions and structural lemmas for Tied Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/TiedRec.lean

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def tEL (D : D7) : D.what₂.Tau → D.host.E →+* D.what₂.LL :=
  fun τ => D.embE.comp (D.host.sigmaOf (D.eTau τ : D.R.GG) : D.host.E →+* D.host.E)
def locAt (X : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E) :
    LocAt D.host.F D.host.E (D.R.N 0) (D.gat u w hg) where
  rk := (X.g u w hg).rk.trans (rank_eq_first_level D.R)
  pl := (X.g u w hg).pl
  eQ := fun v => (X.g u w hg).eQ v _ rfl
  spl := fun v => (X.g u w hg).spl _ ((X.g u w hg).pl v).2
  B := reGL (rank_eq_first_level D.R) _ B
  yG := fun i => reGL (rank_eq_first_level D.R) _ ((X.g u w hg).yG i).1
  gamI := fun i => (reGL (rank_eq_first_level D.R) D.host.E).toMonoidHom.comp
    ((UJ (D.sp.cm.sig : D.host.E →+* D.host.E) D.sp.gram0).subtype.comp ((X.g u w hg).gamI i))
def FrRat (X : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E) : Prop :=
  ∀ (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal),
    (X.g u w hg).fr w' h =
      bc (((RingHom.fst _ _).comp ((X.g u w hg).spl w' h).toRingHom).comp
        (inclE (F := D.host.F) (w'.adicCompletion D.host.F))) B
def StdB (D : D7) (B : GL (Fin D.R.k) D.host.E) : Prop :=
  cT (sigD D : D.host.E →+* D.host.E) (reGL (rank_eq_first_level D.R) D.host.E B).1 * gramN D 0 (Nat.zero_le _) *
      (reGL (rank_eq_first_level D.R) D.host.E B).1 = 1 ∧
  ∀ x : Fin (D.R.N 0) → D.host.E, x ∈ selfDualLatticeCoords D 0 (Nat.zero_le _) ↔
    ∀ a, (((reGL (rank_eq_first_level D.R) D.host.E B)⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 *ᵥ x) a ∈
      (algebraMap (𝓞 D.host.E) D.host.E).range
set_option maxHeartbeats 1000000 in

structure CmpTied (D : D7) (X : Formalism.L2.Herm.Herm0 D) (T : ∀ u : D.what₂.Word, Forms0 D u) (Gt : GatTies D)
    (c : LatCmp D) where

  B : GL (Fin D.R.k) D.host.E
  B_std : StdB D B

  fr_B : ∀ u w hg, FrRat X u w hg B
  tie : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    CmpTie ((T u).cls0).lev (embT D) D.what₂.embLL (tEL D) (D.gat u w hg) (c.embW u w hg)
      (locAt X u w hg B) (Gt.gat_pos u w hg)
      (fun x cl z => (D.fm u).emb 0 x cl (((T u).val0).eY.symm z))
      ((T u).cls0).y (c.cmp u w hg)
end Formalism.L2.G.Cmp
end


