-- Prove2me | Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
-- name    : Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:12:44.835056+00:00
-- url     : https://prove2.me/theorems/cda916c4-ca54-54d5-82e6-fa1e08b503d3
-- title:
--   Nat Act RVtup R
-- statement:
--   Definitions and structural lemmas for Nat Act RVtup R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/NatActRVtupR.lean

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
variable (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
def RatInU : Prop := ∀ γ : GL (Fin n) E, γ ∈ UJ (σ : E →+* E) J →
  bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F)
def AdExt : Prop := ∀ x : V, ∃ fa ∈ AdFun S emb, ∀ c, fa (yc c) = embV x c
def PtOne : Prop :=
  ∀ (i : G.comp) (L : G.P.Tup) (g g' : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v)) (x x' : UPts σ J (FiniteAdeleRing (𝓞 F) F)),
    (∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) →
    (∀ v, L v = colSpan (G.P.W v) (g' v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))) →
    A.IsPt i g x.1 → A.IsPt i g' x'.1 → ∃ κ : S.U, x'.1 = x.1 * κ.1 ∧ (S.chi κ : ℂ) = 1
def EvRatPt : Prop :=
  ∀ (x : V) (c : cls) (γ : GL (Fin n) E), γ ∈ UJ (σ : E →+* E) J → ∀ κ : S.U,
    ∃ Q ∈ VtupR G.P LL, ∀ z z' : Frames (gramC J emb), IsTr (atInf emb γ) z' z →
      evC G.P A.rk pos (gramC J emb) (crdB emb A.B) (MvPolynomial.map embLL Q) z = (S.chi κ : ℂ) * embV x c z'
variable {S emb embLL G A pos embV yc}
def ptU (hU : RatInU (F := F) (σ := σ) (J := J)) (γ : GL (Fin n) E) (hγ : γ ∈ UJ (σ : E →+* E) J)
    (y : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (κ : S.U) : UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
  ⟨bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y.1 * κ.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (hU γ hγ) y.2) ((S.U_eq κ.1).1 κ.2).1⟩
variable (S emb embLL G A pos embV yc) in

def EvRatRep : Prop :=
  ∀ (x : V) (c : cls), ∃ Q ∈ VtupR G.P LL, ∀ z : Frames (gramC J emb),
    evC G.P A.rk pos (gramC J emb) (crdB emb A.B) (MvPolynomial.map embLL Q) z = embV x c z
variable (S embLL) in

def ChiRatAll : Prop := ∀ κ : S.U, ∃ r : LL, embLL r = (S.chi κ : ℂ)
variable (G A pos) in

def VtupStab (tE : Tau → E →+* LL) : Prop :=
  ∀ γ : GL (Fin n) E, γ ∈ UJ (σ : E →+* E) J → ∀ Q ∈ VtupR G.P LL,
    natActR G.P LL (blkLL A σ tE pos γ) Q ∈ VtupR G.P LL
section Stab
variable {p' : ℕ} {O' Kf' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Field Kf'] [Algebra O' Kf']
  (P : Places p' O' Kf')
end Stab
end Formalism.L2.G.Cmp


