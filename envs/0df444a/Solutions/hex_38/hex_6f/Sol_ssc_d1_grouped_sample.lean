-- Prove2me | solution 1 for ssc_d1_grouped_sample
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:21.99356+00:00
-- url     : https://prove2.me/submissions/399bb0f5-bec2-4a8a-8ba3-71885a7b131a

import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments
import Theorems.hex_1d.hex_ac.Thm_ssc_d1_sample_children
import Theorems.hex_80.hex_72.Thm_ssc_d1_group_assignment
import Theorems.hex_e6.hex_96.Thm_ssc_d1_local_vertices


theorem solution {R : Type} [CommRing R] {n r l h modes : ℕ} {m : Fin r → Fin r → ℕ}
    (rowSide colSide : Fin n → Fin r) (lv : Fin l → Fin r) (rv : Fin h → Fin r)
    (lp : Fin l → List (Fin n)) (rp : Fin h → List (Fin n)) (le : Fin l → List Bool → R) (re : Fin h → List Bool → R)
    (leftPorts : ∀ v, ∀ e∈lp v, rowSide e=lv v) (rightPorts : ∀ v, ∀ e∈rp v, colSide e=rv v)
    (W : Fin n → Fin n → R)
    (localValue : ∀ g, Fin (Ssc.D1.portsIn rowSide g).card → Fin (Ssc.D1.localSize rowSide colSide g) → R)
    (coefficient : ∀ g, Fin (Ssc.D1.portsIn rowSide g).card → Ssc.D1.Incoming m g → R)
    (source : Ssc.D1.SourceForms (R:=R) (Ssc.D1.localSize rowSide colSide) m)
    (tier : ∀ t s, Fin (m t s) → ℕ) (order : Fin modes ≃ Σ t, Ssc.D1.Incoming m t)
    (p : ℕ) (hp : 0<p) (precision : (2:R)^p=0)
    (split : ∀ x y g i, (∑ j, W (Ssc.D1.groupedPosition rowSide ⟨g,i⟩) j*(if x j then 1 else 0)) =
      localValue g i (Ssc.D1.packAssignment rowSide colSide (x,y) g) +
        ∑ z : Ssc.D1.Incoming m g, coefficient g i z*((2:R)^(tier g z.1 z.2+1)*
          source g z.1 z.2 (Ssc.D1.packAssignment rowSide colSide (x,y) z.1))) :
    let P := Ssc.D1.groupedRows (fun g => (Ssc.D1.portsIn rowSide g).card)
      (Ssc.D1.retainedEntry rowSide colSide lv rv lp rp le re)
      (Ssc.D1.groupedRead rowSide colSide) localValue coefficient
    Ssc.D1.deformation (Ssc.D1.vertexProduct lp le) (Ssc.D1.vertexProduct rp re) W =
      Ssc.D1.visitExponents (fun acc xs =>
        let code := Ssc.D1.readModeWord p order xs
        acc+(2:R)^(Ssc.D1.codeWeight (fun t s z => tier t s z+1) code)*Finset.univ.prod (Ssc.D1.codedChild P source code))
        (List.ofFn (fun i => tier (order i).1 (order i).2.1 (order i).2.2)) (p-1) [] 0 := by
  classical
  apply ssc_d1_sample_children _ _ _ _ (Ssc.D1.groupedPosition rowSide) (Ssc.D1.packAssignment rowSide colSide)
    _ _ _ _ _ _ _ p hp precision _ _ split
  · intro x y
    rw [ssc_d1_local_vertices rowSide lv lp le leftPorts y,ssc_d1_local_vertices colSide rv rp re rightPorts x,
      ←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    have decode : Ssc.D1.groupBits rowSide colSide g (Ssc.D1.packAssignment rowSide colSide (x,y) g)=
        (Ssc.D1.readGroups rowSide y g,Ssc.D1.readGroups colSide x g) := (Ssc.D1.groupBits rowSide colSide g).apply_symm_apply _
    simp only [Ssc.D1.retainedEntry,decode]
  · intro x y g i
    exact (((ssc_d1_group_assignment rowSide colSide x y).2 g).1 i).symm
