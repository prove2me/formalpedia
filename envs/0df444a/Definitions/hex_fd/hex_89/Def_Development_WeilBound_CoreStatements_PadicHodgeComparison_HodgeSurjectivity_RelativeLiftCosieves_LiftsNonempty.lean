-- Prove2me | Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:02:22.413694+00:00
-- url     : https://prove2.me/theorems/fd89630b-d467-40df-b9ed-4153e57bfc13
-- title:
--   Lifts Nonempty
-- statement:
--   Definitions and structural lemmas for Lifts Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
namespace OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))
def phi {V V' : Z.Opens} (h : V' ≤ V) : Sec q V →ₐ[K] Sec q V' :=
  { (rs h : Γ(Z, V) →+* Γ(Z, V')) with
    commutes' := fun r => by
      have e : q.appLE ⊤ V le_top ≫ Z.presheaf.map (homOfLE h).op = q.appLE ⊤ V' le_top :=
        Scheme.Hom.appLE_map _ _ _
      exact congrArg (fun f => ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f).hom r) e }
theorem ev_res {V V' : Z.Opens} (h : V' ≤ V) (T : Thick (smFun Z q)) (hT : inU q V' T) (hT' : inU q V T)
    (g : Γ(Z, V)) :
    ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T hT (rs h g) =
      ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T hT' g := by
  unfold ev GlobalTheory.Cris.evalAt rs
  have e : (pt (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T).appLE V ⊤ hT' =
      Z.presheaf.map (homOfLE h).op ≫
        (pt (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T).appLE V' ⊤ hT := by
    rw [Scheme.Hom.map_appLE]
  rw [e]
  rfl
def anyLift {V : Z.Opens} (T : (inU q V).FullSubcategory) (g : Sec q V) : T.obj.B :=
  (Ideal.Quotient.mk_surjective
    (ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T.obj T.property g)).choose
theorem anyLift_spec {V : Z.Opens} (T : (inU q V).FullSubcategory) (g : Sec q V) :
    Ideal.Quotient.mk T.obj.J (anyLift q T g) =
      ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T.obj T.property g :=
  (Ideal.Quotient.mk_surjective _).choose_spec
open Classical in

def ext {V V' : Z.Opens} (h : V' ≤ V) (Λ' : Lifts q V') : Lifts q V where
  v T g := if hT : inU q V' T.obj then Λ'.v ⟨T.obj, hT⟩ (rs h g) else anyLift q T g
  hv T g := by
    by_cases hT : inU q V' T.obj
    · rw [dif_pos hT]
      exact (Λ'.hv ⟨T.obj, hT⟩ (rs h g)).trans (ev_res q h T.obj hT T.property g)
    · rw [dif_neg hT]
      exact anyLift_spec q T g
end OmegaRestriction
end CrystallineSemistableComparison.Onto
end


