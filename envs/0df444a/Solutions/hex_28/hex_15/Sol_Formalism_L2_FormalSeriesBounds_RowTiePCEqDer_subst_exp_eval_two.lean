-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePCEqDer.subst_exp_eval_two
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:22:21.016675+00:00
-- url     : https://prove2.me/submissions/4f660d4e-f382-4b94-957f-f3c9cff64d43

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Mathlib.RingTheory.MvPowerSeries.Rename

set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.FormalSeriesBounds
variable {C : Type} [Field C]

private theorem subst_un1 {σ : Type} {dd : ℕ} (a : Fin dd → MvPowerSeries σ C)
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (f : PS C 1 dd) :
    MvPowerSeries.subst (fun p : Fin 1 × Fin dd => a p.2) f = MvPowerSeries.subst a (un1 f) := by
  classical
  let e : Fin dd ≃ Fin 1 × Fin dd :=
    { toFun := fun i => (0, i)
      invFun := Prod.snd
      left_inv := by intro i; rfl
      right_inv := by intro p; exact Prod.ext (Subsingleton.elim _ _) rfl }
  obtain ⟨F, hF⟩ := (MvPowerSeries.renameEquiv C e).surjective f
  have hu : un1 f = F := by
    subst f
    ext μ
    change MvPowerSeries.coeff (Finsupp.mapDomain e μ)
      (MvPowerSeries.rename e F) = MvPowerSeries.coeff μ F
    simpa only [Equiv.coe_toEmbedding, Finsupp.embDomain_eq_mapDomain] using
      MvPowerSeries.coeff_embDomain_rename e.toEmbedding F μ
  rw [hu, ← hF]
  change MvPowerSeries.subst (fun p : Fin 1 × Fin dd => a p.2) (MvPowerSeries.rename e F) = _
  rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.HasSubst.X_comp e)
    (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun p : Fin 1 × Fin dd => ha p.2))]
  congr 1
  funext i
  exact MvPowerSeries.subst_X (MvPowerSeries.hasSubst_of_constantCoeff_zero (fun p : Fin 1 × Fin dd => ha p.2)) (e i)

private theorem subst_ev_two {σ : Type} {dd : ℕ} (a : Fin 2 × Fin dd → MvPowerSeries σ C)
    (ha : ∀ p, MvPowerSeries.constantCoeff (a p) = 0) (g : Fin 2) (f : PS C 1 dd) :
    MvPowerSeries.subst a (ev (n := 2) ![pt C dd g] f) =
      MvPowerSeries.subst (fun i => a (g,i)) (un1 f) := by
  classical
  have hpt : MvPowerSeries.HasSubst (fun p : Fin 1 × Fin dd => ![pt C dd g] p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (by intro p; simp [pt])
  have hA := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  rw [ev, MvPowerSeries.subst_comp_subst_apply hpt hA]
  have hfun : (fun p : Fin 1 × Fin dd => MvPowerSeries.subst a (![pt C dd g] p.1 p.2)) =
      (fun p : Fin 1 × Fin dd => a (g, p.2)) := by
    funext p
    simp only [Matrix.cons_val_fin_one, pt]
    exact MvPowerSeries.subst_X hA _
  rw [hfun]
  exact subst_un1 (fun i => a (g,i)) (fun i => ha (g,i)) f

variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)]
theorem solution {dd : ℕ} (X : RawChart C d I (Fin dd))
    (hE0 : ∀ q : Fin 2 × Fin dd, MvPowerSeries.constantCoeff (X.expPt q.1 q.2) = 0)
    (g' : Fin 2) (f : PS C 1 dd) :
    MvPowerSeries.subst (fun q : Fin 2 × Fin dd => X.expPt q.1 q.2)
      (ev (n := 2) ![pt C dd g'] f) = MvPowerSeries.subst (X.expPt g') (un1 f) := by
  exact subst_ev_two (fun q : Fin 2 × Fin dd => X.expPt q.1 q.2) hE0 g' f

#check solution
#print axioms solution
