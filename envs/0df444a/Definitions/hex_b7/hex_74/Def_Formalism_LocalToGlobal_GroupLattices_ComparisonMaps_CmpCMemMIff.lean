-- Prove2me | Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:17:18.051893+00:00
-- url     : https://prove2.me/theorems/b774b5be-ebd9-558d-945b-8d34bf8e21c5
-- title:
--   Cmp CMem MIff
-- statement:
--   Definitions and structural lemmas for Cmp CMem MIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CmpCMemMIff.lean

import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (e : LL →+* G.Kf) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
def PtRel (i : G.comp) (L : G.P.Tup) (c : cls) : Prop :=
  ∃ (g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (γ : GL (Fin n) E) (κ : S.U),
    (∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) ∧
    γ ∈ UJ (σ : E →+* E) J ∧ A.IsPt i g (bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * (yc c).1 * κ.1)
def ValIntAt (IntAt : V → cls → Prop) : Prop :=
  ∀ (x : V) (i : G.comp) (L : G.P.Tup) (c : cls), G.P.IsLatTup L → PtRel S G A yc i L c →
    (cmpC S emb embLL G e A pos embV yc x i L ∈ G.P.HtupW L ↔ IntAt x c)
variable {S emb embLL G e A pos embV yc}
end Gen
section Rec
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
def IntAtW (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) : Prop :=
  ∀ B : GL (Fin (D.R.N 0)) D.host.E,
    Formalism.L2.Forms.IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c)) B →
    ∃ P ∈ IntSpan D w ((D.fm u).lam 0),
      ∀ z, (D.fm u).emb 0 x c z =
        fnOf _ (shiftOf (lamT u 0)) (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1) P
          (((T u).val0).eY z)
def ValIntRec (T : ∀ u : D.what₂.Word, Forms0 D u) (Gt : GatTies D) (I : CmpIn D X) : Prop :=
  ∀ u w hg, ValIntAt ((T u).cls0).lev (embT D) D.what₂.embLL (D.gat u w hg) (I.embW u w hg)
    (locAt X u w hg I.B) (Gt.gat_pos u w hg) (embFr T u) ((T u).cls0).y (IntAtW T u w)
def LocWCrit (T : ∀ u : D.what₂.Word, Forms0 D u) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V),
    x ∈ locW D.what₂.places w ((D.fm u).lat 0).L ↔ ∀ c, IntAtW T u w x c
def LocWBack (T : ∀ u : D.what₂.Word, Forms0 D u) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (x : ((D.fm u).lat 0).V),
    (∀ c, IntAtW T u w x c) → x ∈ locW D.what₂.places w ((D.fm u).lat 0).L
end Rec
end Formalism.L2.G.Cmp


