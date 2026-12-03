-- Prove2me | Definitions.hex_d7.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieEvR
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieEvR
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T09:15:51.383842+00:00
-- url     : https://prove2.me/theorems/d7613bca-866d-508a-8fa7-b47bdd71ee4c
-- title:
--   Tie Ev R
-- statement:
--   Definitions and structural lemmas for Tie Ev R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TieEvR.lean

import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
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
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
namespace Formalism.L2.G
open Formalism.L2.G.Cmp
section Gen
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {n : ℕ} {LL : Type} [Field LL]
def blkMod (R : Type) [Field R] (v : Fin P.nV) (s : Fin (P.n' v)) :
    Submodule R (MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) R) :=
  if Antitone (lamAt (P.lam0 v) s) then dualWeyl R (P.m + 1) (P.m + 1) (nuOf (lamAt (P.lam0 v) s)) else ⊥
def BlockRational (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (G M : Tau → Matrix (Fin n) (Fin n) ℂ)
    (embLL : LL →+* ℂ) (lam : Tau → DomWeight n) : Prop :=
  ∀ v (s : Fin (P.n' v)) (f : MvPolynomial (Fin n × Fin n) ℤ), f ∈ delSq ℤ n (lam (pos ⟨v, s⟩)) →
    ∃ F ∈ blkMod P LL v s, ∀ y : Frames G,
      (zAt P h pos M y.1 v s).det ^ (eAt P v s) *
          eval (fun x => zAt P h pos M y.1 v s x.1 x.2) (MvPolynomial.map embLL F) =
        (y.1 (pos ⟨v, s⟩)).det ^ (lam (pos ⟨v, s⟩)).detShift *
          eval (fun x => y.1 (pos ⟨v, s⟩) x.1 x.2) (MvPolynomial.map (Int.castRingHom ℂ) f)
variable {P}
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
def BlockRationalityAtPlace (X : Formalism.L2.Herm.Herm0 D) (Gt : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (B : GL (Fin D.R.k) D.host.E) : Prop :=
  BlockRational (D.gat u w hg).P (locAt X u w hg B).rk (Gt.gat_pos u w hg) (gramC (gramN D 0 (Nat.zero_le _)) (embT D))
    (crdB (embT D) (locAt X u w hg B).B) D.what₂.embLL ((D.fm u).lam 0)
end Formalism.L2.G


