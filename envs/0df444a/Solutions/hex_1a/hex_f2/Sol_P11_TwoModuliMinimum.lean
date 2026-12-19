-- Prove2me | solution 1 for P11_TwoModuliMinimum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:27:48.986302+00:00
-- url     : https://prove2.me/submissions/b6d51ffe-6038-4336-9ce7-dee6d12f1cfb

import Definitions.hex_dd.hex_df.Def_P11_TwoModuliMinimumModel

namespace TwoModuliMinimum

theorem p11_two_mod_lattice (u v : Int) :
    ((255 : Int) ∣ 116*u+75*v) ∧ ((127 : Int) ∣ 4*u+13*v) ↔
      ∃ k j : Int, u=15*k ∧ v= -200*k+2159*j := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let k := 187*a-55*v-85*u
    have hk : u = 15*k := by dsimp [k]; omega
    let l := 7*a-2*v-48*k
    have hv : v = 4*k+17*l := by dsimp [l]; omega
    let c := 42*b-37*k-73*l
    have hc : 5*k+11*l = 127*c := by dsimp [c]; omega
    let j := 104*c-9*l-4*k
    have hl : l = -12*k+127*j := by dsimp [j]; omega
    exact ⟨k,j,hk,by omega⟩
  · rintro ⟨k,j,hu,hv⟩
    constructor
    · exact ⟨-52*k+635*j, by omega⟩
    · exact ⟨-20*k+221*j, by omega⟩

theorem lattice (x y z : Int) : divisible x y z ↔
    ∃ k j : Int, x - z = 15*k ∧ y - z = -200*k + 2159*j := by
  rw [← p11_two_mod_lattice]
  unfold divisible value
  let u := x-z
  let v := y-z
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a-10953*u+5471*v, by dsimp [u,v]; omega⟩,
      ⟨51*(b-21993*u+10985*v)-2*(4*u+13*v), by dsimp [u,v]; omega⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a+10953*u-5471*v, by dsimp [u,v]; omega⟩,
      ⟨5*b+21993*u-10985*v, by dsimp [u,v]; omega⟩⟩

theorem p11_lattice_excludes_79 (x y z k j : Int)
    (hx : -79 ≤ x ∧ x ≤ 79) (hy : -79 ≤ y ∧ y ≤ 79)
    (hz : -79 ≤ z ∧ z ≤ 79)
    (hu : x - z = 15*k) (hv : y - z = -200*k + 2159*j) :
    x = y ∧ y = z := by
  have hk : -10 ≤ k ∧ k ≤ 10 := by omega
  by_cases h : 0 ≤ k
  · by_cases kzero : k = 0
    · omega
    have kj : j = 1 := by omega
    omega
  · have kj : j = -1 := by omega
    omega

end TwoModuliMinimum

open TwoModuliMinimum

theorem solution : TwoModuliMinimum.Statement := by
  refine ⟨lattice, ?_, ?_⟩
  · intro x y z hd hn
    obtain ⟨k, j, hu, hv⟩ := (lattice x y z).mp hd
    unfold cost
    by_cases small : max x.natAbs (max y.natAbs z.natAbs) ≤ 79
    · obtain ⟨hxy, hyz⟩ := p11_lattice_excludes_79 x y z k j
        (by omega) (by omega) (by omega) hu hv
      apply False.elim
      apply hn
      unfold value
      rw [hxy, hyz]
      omega
    · omega
  · unfold divisible value cost
    decide

#print axioms TwoModuliMinimum.p11_two_mod_lattice
#print axioms TwoModuliMinimum.lattice
#print axioms TwoModuliMinimum.p11_lattice_excludes_79
#print axioms solution
