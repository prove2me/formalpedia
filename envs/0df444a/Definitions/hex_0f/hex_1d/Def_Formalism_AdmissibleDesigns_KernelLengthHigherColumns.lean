-- Prove2me | Definitions.hex_0f.hex_1d.Def_Formalism_AdmissibleDesigns_KernelLengthHigherColumns
-- name    : Formalism_AdmissibleDesigns_KernelLengthHigherColumns
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:47:43.746648+00:00
-- url     : https://prove2.me/theorems/0f1d0433-ba84-5828-b9e6-fb28a7526e09
-- title:
--   Kernel Length Higher Columns
-- statement:
--   Definitions and structural lemmas for Kernel Length Higher Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/KernelLengthHigherColumns.lean

import Definitions.hex_8e.hex_ff.Def_Formalism_AdmissibleDesigns_H1MapMemLcH1
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
namespace Formalism.MainNotions.N.K.H0
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.NG Formalism.BasicNotions Formalism.RepresentationBoundsCohomology.FIN
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
section Gen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
def kogTo (k : ℕ) : KOG O k →ₗ[O] (Fin k → KO O) :=
  Submodule.liftQ _ (LinearMap.compLeft (1 : Submodule O (FractionRing O)).mkQ (Fin k)) (by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker]
    funext a
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨u a, rfl⟩))
theorem kogTo_mk (k : ℕ) (v : Fin k → FractionRing O) :
    kogTo k (Submodule.Quotient.mk v : KOG O k) = fun a => (Submodule.Quotient.mk (v a) : KO O) := rfl
theorem kogTo_bijective (k : ℕ) : Function.Bijective (kogTo (O := O) k) := by
  constructor
  · intro x y hxy
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [kogTo_mk, kogTo_mk] at hxy
    refine (Submodule.Quotient.eq _).2 ?_
    have h : ∀ a, v a - w a ∈ (1 : Submodule O (FractionRing O)) := fun a =>
      (Submodule.Quotient.eq _).1 (congrFun hxy a)
    choose u hu using fun a => Submodule.mem_one.1 (h a)
    exact ⟨u, funext fun a => hu a⟩
  · intro f
    choose c hc using fun a => Submodule.Quotient.mk_surjective (1 : Submodule O (FractionRing O)) (f a)
    refine ⟨Submodule.Quotient.mk c, ?_⟩
    rw [kogTo_mk]
    funext a
    exact hc a
def kogEq (k : ℕ) : KOG O k ≃ₗ[O] (Fin k → KO O) := LinearEquiv.ofBijective (kogTo k) (kogTo_bijective k)
end Gen
structure FinCore : Prop where
  w : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i), TruncatedSeriesCountingIdentities.admG2 i r ρ π →
    ∀ w ∈ placesOver D.host.E (D.nd.l i),
      Module.length (D.nd.O i) ↥(Representation.invariants ((Br.WKO i ρ π).comp (decS D.nd w))) < ⊤
  e : ∀ (D : D7) (i : D.nd.Loc), ∀ w ∈ placesOver D.host.E (D.nd.l i), ∀ e : ℕ, 0 < e →
    Module.length (D.nd.O i) ↥(Representation.invariants ((Formalism.MainNotions.N.Glob.KOtw D.nd i (e : ℤ)).comp (decS D.nd w))) < ⊤
def e0 {D : D7} : Fin D.R.r ≃ {a // RepresentationBoundsCohomology.blk D.R a = 0} := RepresentationBoundsCohomology.blockZeroEquiv D.R.r D.R.t
section Rec
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
def toKOG : blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0 →ₗ[D.nd.O i] KOG (D.nd.O i) D.R.r where
  toFun m := (kogEq D.R.r).symm (fun a => m (e0 a))
  map_add' a b := by rw [← map_add]; rfl
  map_smul' c a := by rw [RingHom.id_apply, ← map_smul]; rfl
variable [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
def h0d (w : ℕ) : ℕ∞ :=
  Module.length (D.nd.O i) (LinearMap.ker (colDO (O := D.nd.O i) (M := blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0) Dd.r Dd.χ
    ((decs D.host.E (Aw i dc)) w)))
end Rec
end Formalism.MainNotions.N.K.H0
end


