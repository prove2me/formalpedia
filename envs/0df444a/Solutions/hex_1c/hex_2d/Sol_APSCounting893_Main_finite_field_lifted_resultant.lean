-- Prove2me | solution 1 for APSCounting893.Main.finite_field_lifted_resultant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:50:08.276656+00:00
-- url     : https://prove2.me/submissions/99deb74c-0bd8-4ba5-a5d4-1927406717a9

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
lemma finite_field_lifted_resultant_proof
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (g : Polynomial ℤ) (hMonic : g.Monic)
    (hLift : g.map (Int.castRingHom (ZMod p))=f)
    (n : ℕ) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) (Polynomial ℤ)) :
    let κ : Polynomial ℤ →+* AdjoinRoot f :=
      Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
    κ ((homogeneousResultant d G) %ₘ g)=
      homogeneousResultant d (fun i => MvPolynomial.map κ (G i)) ∧
      ((homogeneousResultant d G) %ₘ g).natDegree<g.natDegree := by
  classical
  dsimp only
  let κ : Polynomial ℤ →+* (AdjoinRoot f) :=
    Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
  have hComposition : (AdjoinRoot.of f).comp
      (Int.castRingHom (ZMod p))=Int.castRingHom (AdjoinRoot f) := by
    ext z
    simp
  have hgRoot : Polynomial.eval₂ (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f) g=0 := by
    rw [←hComposition,←Polynomial.eval₂_map,hLift]
    exact AdjoinRoot.eval₂_root f
  have hRemainder := Polynomial.eval₂_modByMonic_eq_self_of_root
    (p:=homogeneousResultant d G) hgRoot
  refine ⟨hRemainder.trans (resultant_map_any_ring κ d G),?_⟩
  apply Polynomial.natDegree_modByMonic_lt _ hMonic
  intro hgOne
  rw [hgOne,Polynomial.map_one] at hLift
  apply hf.not_isUnit
  rw [←hLift]
  exact isUnit_one
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (g : Polynomial ℤ) (hMonic : g.Monic)
    (hLift : g.map (Int.castRingHom (ZMod p))=f)
    (n : ℕ) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin n) (Polynomial ℤ)) :
    let κ : Polynomial ℤ →+* AdjoinRoot f :=
      Polynomial.eval₂RingHom (Int.castRingHom (AdjoinRoot f)) (AdjoinRoot.root f)
    κ ((homogeneousResultant d G) %ₘ g)=
      homogeneousResultant d (fun i => MvPolynomial.map κ (G i)) ∧
      ((homogeneousResultant d G) %ₘ g).natDegree<g.natDegree := by
  exact APSCounting893.Main.finite_field_lifted_resultant_proof p hp f hf g hMonic hLift n d G
