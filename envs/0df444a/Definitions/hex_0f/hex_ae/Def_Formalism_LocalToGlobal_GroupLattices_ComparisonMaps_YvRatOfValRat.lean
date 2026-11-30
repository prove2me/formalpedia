-- Prove2me | Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:17:17.145578+00:00
-- url     : https://prove2.me/theorems/0faee5fe-6275-5d73-b9c1-3da03a3f3219
-- title:
--   Yv Rat Of Val Rat
-- statement:
--   Definitions and structural lemmas for Yv Rat Of Val Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
section Gen
variable {LL Kf : Type} [Field LL] [Field Kf] (e : LL →+* Kf)
variable {V W T : Type} [AddCommGroup V] [Module LL V] [AddCommGroup W] [Module Kf W]
  (ev : T → W →ₗ[Kf] Kf) (cmp : V →+ W)
def IsRat (F : W) : Prop := ∀ t, ev t F ∈ Set.range e
def descOp (hsm : ∀ (a : LL) x, cmp (a • x) = e a • cmp x) (hinj : Function.Injective cmp) (Tp : W →ₗ[Kf] W)
    (h : ∀ x, ∃ y, cmp y = Tp (cmp x)) : V →ₗ[LL] V where
  toFun x := Classical.choose (h x)
  map_add' x y := by
    apply hinj
    have h1 := Classical.choose_spec (h (x + y))
    have h2 := Classical.choose_spec (h x)
    have h3 := Classical.choose_spec (h y)
    rw [map_add cmp (Classical.choose (h x)), h1, h2, h3, map_add, map_add]
  map_smul' a x := by
    apply hinj
    have h1 := Classical.choose_spec (h (a • x))
    have h2 := Classical.choose_spec (h x)
    rw [RingHom.id_apply, hsm a (Classical.choose (h x)), h1, h2, hsm, map_smul]
end Gen
section Pl
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) (α : Type) {LL : Type} [Field LL] (e : LL →+* Kf)
abbrev FnP : Type := α → P.Tup → P.Xsp
def evP (t : α × P.Tup × ((Σ v : Fin P.nV, Fin (P.n' v) × (Fin (P.m + 1) × Fin (P.m + 1))) →₀ ℕ)) :
    FnP P α →ₗ[Kf] Kf :=
  (MvPolynomial.lcoeff Kf t.2.2) ∘ₗ (LinearMap.proj t.2.1) ∘ₗ (LinearMap.proj t.1)
def RatFnP (F : FnP P α) : Prop := ∀ i L, ∃ Q : MvPolynomial _ LL, MvPolynomial.map e Q = F i L
end Pl
section Loc
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)
abbrev evG := evP G.P G.comp
abbrev RatFn (F : G.Fn) : Prop := RatFnP G.P G.comp e F
def yK (v : Fin G.P.nV) : G.Fn →ₗ[G.Kf] G.Fn where
  toFun := G.yv v
  map_add' F F' := (LatticeSystems.yEnd G v).map_add F F'
  map_smul' c F := by
    funext i L
    show Level.yv (P := G.P) v ((c • F) i) L = c • Level.yv (P := G.P) v (F i) L
    rw [LatticeSystems.ef_yv_eq, LatticeSystems.ef_yv_eq, smul_comm c]
    congr 1
    rw [Finset.smul_sum]
    rfl
end Loc
section Rec
variable {D : D7} (c : LatCmp D)
def ValRat : Prop :=
  ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (x : ((D.fm u).lat 0).V)
    (i : (D.gat u w hg).comp) (L : (D.gat u w hg).P.Tup), (D.gat u w hg).P.IsLatTup L →
    ∃ Q : MvPolynomial _ D.what₂.LL, MvPolynomial.map (c.embW u w hg) Q = c.cmp u w hg x i L
end Rec
end Formalism.L2.G.Cmp


