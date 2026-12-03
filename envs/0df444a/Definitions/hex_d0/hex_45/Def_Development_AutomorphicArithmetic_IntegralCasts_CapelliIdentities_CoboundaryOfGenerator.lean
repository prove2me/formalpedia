-- Prove2me | Definitions.hex_d0.hex_45.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoboundaryOfGenerator
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T19:56:36.649541+00:00
-- url     : https://prove2.me/theorems/d0458281-0807-5635-a8d9-c752a28842f6
-- title:
--   Coboundary Of Generator
-- statement:
--   Definitions and structural lemmas for Coboundary Of Generator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CoboundaryOfGenerator.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable def UpperTheory.Reformulated.B.CoboundaryOfGenerator.ContAction.{u_1, u_2, u_3} :
    {R : Type u_1} →
      [inst : CommRing R] →
        {G : Type u_2} →
          [inst_1 : Group G] →
            [TopologicalSpace G] →
              {M : Type u_3} →
                [inst_3 : AddCommGroup M] →
                  [inst_4 :
                      @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_3)] →
                    [TopologicalSpace M] →
                      @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 →
                        Prop :=
    fun {R : Type u_1} [inst : CommRing R] {G : Type u_2} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_3}
        [inst_3 : AddCommGroup M]
        [inst_4 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_3)]
        [inst_5 : TopologicalSpace M]
        (rho :
          @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4) ↦
      @Continuous (Prod G M) M (@instTopologicalSpaceProd G M inst_2 inst_5) inst_5 fun (p : Prod G M) ↦
        @DFunLike.coe
          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
          M (fun (x : M) ↦ M)
          (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_3)
            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
            (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
          (@DFunLike.coe
            (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
            G
            (fun (x : G) ↦
              @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@RingHom.id R
                  (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
            (@MonoidHom.instFunLike G
              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@RingHom.id R
                  (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
              (@MulOneClass.toMulOne G
                (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
              (@MulOneClass.toMulOne
                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                (@MulZeroOneClass.toMulOneClass
                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  (@instMulZeroOneClassOfSemiring
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
            rho (@Prod.fst G M p))
          (@Prod.snd G M p)

private theorem UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux2.{u_1, u_2, u_3} :
    ∀ {R : Type u_3} [inst : CommRing R] {G : Type u_1} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_2}
      [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      [inst_5 : TopologicalSpace M] [@IsTopologicalAddGroup M inst_5 (@AddCommGroup.toAddGroup M inst_3)]
      (rho :
        @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
      {f f' : G → M},
      @Membership.mem (G → M) (Set (G → M)) (@Set.instMembership (G → M))
          (@Set.ofPred (G → M) fun (f : G → M) ↦
            And (@Continuous G M inst_2 inst_5 f)
              (∀ (g h : G),
                @Eq M
                  (f
                    (@HMul.hMul G G G
                      (@instHMul G
                        (@MulOne.toMul G
                          (@MulOneClass.toMulOne G
                            (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                      g h))
                  (@HAdd.hAdd M M M
                    (@instHAdd M
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                    (f g)
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                      (@DFunLike.coe
                        (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
                        G
                        (fun (x : G) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                        (@MonoidHom.instFunLike G
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@MulOneClass.toMulOne G
                            (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                  inst_4 inst_4)
                                (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                        rho g)
                      (f h)))))
          f →
        @Membership.mem (G → M) (Set (G → M)) (@Set.instMembership (G → M))
            (@Set.ofPred (G → M) fun (f : G → M) ↦
              And (@Continuous G M inst_2 inst_5 f)
                (∀ (g h : G),
                  @Eq M
                    (f
                      (@HMul.hMul G G G
                        (@instHMul G
                          (@MulOne.toMul G
                            (@MulOneClass.toMulOne G
                              (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                        g h))
                    (@HAdd.hAdd M M M
                      (@instHAdd M
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                      (f g)
                      (@DFunLike.coe
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        M (fun (x : M) ↦ M)
                        (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                        (@DFunLike.coe
                          (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
                          G
                          (fun (x : G) ↦
                            @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                          (@MonoidHom.instFunLike G
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@MulOneClass.toMulOne G
                              (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                            (@MulOneClass.toMulOne
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@MulZeroOneClass.toMulOneClass
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                  inst_4 inst_4)
                                (@instMulZeroOneClassOfSemiring
                                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.id R
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                    inst_4 inst_4)
                                  (@Module.End.instSemiring R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                          rho g)
                        (f h)))))
            f' →
          And
            (@Continuous G M inst_2 inst_5
              (@HAdd.hAdd (G → M) (G → M) (G → M)
                (@instHAdd (G → M)
                  (@AddZero.toAdd (G → M)
                    (@AddZeroClass.toAddZero (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))
                f f'))
            (∀ (g h : G),
              @Eq M
                (@HAdd.hAdd (G → M) (G → M) (G → M)
                  (@instHAdd (G → M)
                    (@AddZero.toAdd (G → M)
                      (@AddZeroClass.toAddZero (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                              @AddCommGroup.toAddCommMonoid M inst_3))))))
                  f f'
                  (@HMul.hMul G G G
                    (@instHMul G
                      (@MulOne.toMul G
                        (@MulOneClass.toMulOne G
                          (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                    g h))
                (@HAdd.hAdd M M M
                  (@instHAdd M
                    (@AddCommMagma.toAdd M
                      (@AddCommSemigroup.toAddCommMagma M
                        (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                  (@HAdd.hAdd (G → M) (G → M) (G → M)
                    (@instHAdd (G → M)
                      (@AddZero.toAdd (G → M)
                        (@AddZeroClass.toAddZero (G → M)
                          (@AddMonoid.toAddZeroClass (G → M)
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                                @AddCommGroup.toAddCommMonoid M inst_3))))))
                    f f' g)
                  (@DFunLike.coe
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    M (fun (x : M) ↦ M)
                    (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                    (@DFunLike.coe
                      (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3)
                        inst_4)
                      G
                      (fun (x : G) ↦
                        @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                      (@MonoidHom.instFunLike G
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@MulOneClass.toMulOne G
                          (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                        (@MulOneClass.toMulOne
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@MulZeroOneClass.toMulOneClass
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@instMulZeroOneClassOfSemiring
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                      rho g)
                    (@HAdd.hAdd (G → M) (G → M) (G → M)
                      (@instHAdd (G → M)
                        (@AddZero.toAdd (G → M)
                          (@AddZeroClass.toAddZero (G → M)
                            (@AddMonoid.toAddZeroClass (G → M)
                              (@AddCommMonoid.toAddMonoid (G → M)
                                (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                                  @AddCommGroup.toAddCommMonoid M inst_3))))))
                      f f' h)))) := by
  intro R _ G _ _ M _ _ _ _ rho f f' hf hf'
  obtain ⟨hc, hf⟩ := hf
  obtain ⟨hc', hf'⟩ := hf'
  refine ⟨hc.add hc', fun g h => ?_⟩
  simp only [Pi.add_apply, hf g h, hf' g h, map_add]
  abel

private theorem UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux3.{u_1, u_2, u_3} :
    ∀ {R : Type u_3} [inst : CommRing R] {G : Type u_1} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_2}
      [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      [inst_5 : TopologicalSpace M]
      (rho :
        @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4),
      And
        (@Continuous G M inst_2 inst_5
          (@OfNat.ofNat (G → M) (nat_lit 0)
            (@Zero.toOfNat0 (G → M)
              (@AddZero.toZero (G → M)
                (@AddZeroClass.toAddZero (G → M)
                  (@AddMonoid.toAddZeroClass (G → M)
                    (@AddCommMonoid.toAddMonoid (G → M)
                      (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))))
        (∀ (g h : G),
          @Eq M
            (@OfNat.ofNat (G → M) (nat_lit 0)
              (@Zero.toOfNat0 (G → M)
                (@AddZero.toZero (G → M)
                  (@AddZeroClass.toAddZero (G → M)
                    (@AddMonoid.toAddZeroClass (G → M)
                      (@AddCommMonoid.toAddMonoid (G → M)
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))
              (@HMul.hMul G G G
                (@instHMul G
                  (@MulOne.toMul G
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                g h))
            (@HAdd.hAdd M M M
              (@instHAdd M
                (@AddCommMagma.toAdd M
                  (@AddCommSemigroup.toAddCommMagma M
                    (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
              (@OfNat.ofNat (G → M) (nat_lit 0)
                (@Zero.toOfNat0 (G → M)
                  (@AddZero.toZero (G → M)
                    (@AddZeroClass.toAddZero (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))))))
                g)
              (@DFunLike.coe
                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                M (fun (x : M) ↦ M)
                (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_3)
                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                (@DFunLike.coe
                  (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3)
                    inst_4)
                  G
                  (fun (x : G) ↦
                    @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  (@MonoidHom.instFunLike G
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                    (@MulOneClass.toMulOne
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (@MulZeroOneClass.toMulOneClass
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@instMulZeroOneClassOfSemiring
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                  rho g)
                (@OfNat.ofNat (G → M) (nat_lit 0)
                  (@Zero.toOfNat0 (G → M)
                    (@AddZero.toZero (G → M)
                      (@AddZeroClass.toAddZero (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                              @AddCommGroup.toAddCommMonoid M inst_3))))))
                  h)))) := by
  intro R _ G _ _ M _ _ _ rho
  exact ⟨continuous_const, fun g h => by simp⟩

private theorem UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux4.{u_1, u_2, u_3} :
    ∀ {R : Type u_3} [inst : CommRing R] {G : Type u_1} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_2}
      [inst_3 : AddCommGroup M]
      [inst_4 :
        @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_3)]
      [inst_5 : TopologicalSpace M]
      [@ContinuousConstSMul R M inst_5
          (@SMulZeroClass.toSMul R M
            (@AddZero.toZero M
              (@AddZeroClass.toAddZero M
                (@AddMonoid.toAddZeroClass M
                  (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))))
            (@DistribSMul.toSMulZeroClass R M
              (@AddMonoid.toAddZeroClass M
                (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))
              (@DistribMulAction.toDistribSMul R M
                (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3)))
                (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))]
      (rho :
        @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
      (c : R) (f : G → M),
      @Membership.mem (G → M) (Set (G → M)) (@Set.instMembership (G → M))
          (@Set.ofPred (G → M) fun (f : G → M) ↦
            And (@Continuous G M inst_2 inst_5 f)
              (∀ (g h : G),
                @Eq M
                  (f
                    (@HMul.hMul G G G
                      (@instHMul G
                        (@MulOne.toMul G
                          (@MulOneClass.toMulOne G
                            (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                      g h))
                  (@HAdd.hAdd M M M
                    (@instHAdd M
                      (@AddCommMagma.toAdd M
                        (@AddCommSemigroup.toAddCommMagma M
                          (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                    (f g)
                    (@DFunLike.coe
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      M (fun (x : M) ↦ M)
                      (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                      (@DFunLike.coe
                        (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
                        G
                        (fun (x : G) ↦
                          @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                        (@MonoidHom.instFunLike G
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@MulOneClass.toMulOne G
                            (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                          (@MulOneClass.toMulOne
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@MulZeroOneClass.toMulOneClass
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@instMulZeroOneClassOfSemiring
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                  inst_4 inst_4)
                                (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                        rho g)
                      (f h)))))
          f →
        And
          (@Continuous G M inst_2 inst_5
            (@HSMul.hSMul R (G → M) (G → M)
              (@instHSMul R (G → M)
                (@SMulZeroClass.toSMul R (G → M)
                  (@AddZero.toZero (G → M)
                    (@AddZeroClass.toAddZero (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))))
                  (@DistribSMul.toSMulZeroClass R (G → M)
                    (@AddMonoid.toAddZeroClass (G → M)
                      (@AddCommMonoid.toAddMonoid (G → M)
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                    (@DistribMulAction.toDistribSMul R (G → M)
                      (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                      (@AddCommMonoid.toAddMonoid (G → M)
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                      (@Module.toDistribMulAction R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                        (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
              c f))
          (∀ (g h : G),
            @Eq M
              (@HSMul.hSMul R (G → M) (G → M)
                (@instHSMul R (G → M)
                  (@SMulZeroClass.toSMul R (G → M)
                    (@AddZero.toZero (G → M)
                      (@AddZeroClass.toAddZero (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))))
                    (@DistribSMul.toSMulZeroClass R (G → M)
                      (@AddMonoid.toAddZeroClass (G → M)
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                      (@DistribMulAction.toDistribSMul R (G → M)
                        (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                        (@AddCommMonoid.toAddMonoid (G → M)
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                        (@Module.toDistribMulAction R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                          (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
                c f
                (@HMul.hMul G G G
                  (@instHMul G
                    (@MulOne.toMul G
                      (@MulOneClass.toMulOne G
                        (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                  g h))
              (@HAdd.hAdd M M M
                (@instHAdd M
                  (@AddCommMagma.toAdd M
                    (@AddCommSemigroup.toAddCommMagma M
                      (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                (@HSMul.hSMul R (G → M) (G → M)
                  (@instHSMul R (G → M)
                    (@SMulZeroClass.toSMul R (G → M)
                      (@AddZero.toZero (G → M)
                        (@AddZeroClass.toAddZero (G → M)
                          (@AddMonoid.toAddZeroClass (G → M)
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                                @AddCommGroup.toAddCommMonoid M inst_3)))))
                      (@DistribSMul.toSMulZeroClass R (G → M)
                        (@AddMonoid.toAddZeroClass (G → M)
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                        (@DistribMulAction.toDistribSMul R (G → M)
                          (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                          (@AddCommMonoid.toAddMonoid (G → M)
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                          (@Module.toDistribMulAction R (G → M)
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                            (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
                  c f g)
                (@DFunLike.coe
                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                  M (fun (x : M) ↦ M)
                  (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_3)
                    (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                  (@DFunLike.coe
                    (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3)
                      inst_4)
                    G
                    (fun (x : G) ↦
                      @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                    (@MonoidHom.instFunLike G
                      (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@RingHom.id R
                          (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                        M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4)
                      (@MulOneClass.toMulOne G
                        (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                      (@MulOneClass.toMulOne
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        (@MulZeroOneClass.toMulOneClass
                          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@RingHom.id R
                              (@Semiring.toNonAssocSemiring R
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                            M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                            inst_4)
                          (@instMulZeroOneClassOfSemiring
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                    rho g)
                  (@HSMul.hSMul R (G → M) (G → M)
                    (@instHSMul R (G → M)
                      (@SMulZeroClass.toSMul R (G → M)
                        (@AddZero.toZero (G → M)
                          (@AddZeroClass.toAddZero (G → M)
                            (@AddMonoid.toAddZeroClass (G → M)
                              (@AddCommMonoid.toAddMonoid (G → M)
                                (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦
                                  @AddCommGroup.toAddCommMonoid M inst_3)))))
                        (@DistribSMul.toSMulZeroClass R (G → M)
                          (@AddMonoid.toAddZeroClass (G → M)
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
                          (@DistribMulAction.toDistribSMul R (G → M)
                            (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                            (@AddCommMonoid.toAddMonoid (G → M)
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3))
                            (@Module.toDistribMulAction R (G → M)
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                              (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))))
                    c f h)))) := by
  intro R _ G _ _ M _ _ _ _ rho c f hf
  obtain ⟨hc, hf⟩ := hf
  refine ⟨hc.const_smul c, fun g h => ?_⟩
  simp only [Pi.smul_apply, hf g h, map_smul, smul_add]

noncomputable def UpperTheory.Reformulated.B.CoboundaryOfGenerator.Z1.{u_1, u_2, u_3} :
    {R : Type u_1} →
      [inst : CommRing R] →
        {G : Type u_2} →
          [inst_1 : Group G] →
            [TopologicalSpace G] →
              {M : Type u_3} →
                [inst_3 : AddCommGroup M] →
                  [inst_4 :
                      @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_3)] →
                    [inst_5 : TopologicalSpace M] →
                      [@IsTopologicalAddGroup M inst_5 (@AddCommGroup.toAddGroup M inst_3)] →
                        [@ContinuousConstSMul R M inst_5
                              (@SMulZeroClass.toSMul R M
                                (@AddZero.toZero M
                                  (@AddZeroClass.toAddZero M
                                    (@AddMonoid.toAddZeroClass M
                                      (@SubNegMonoid.toAddMonoid M
                                        (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))))
                                (@DistribSMul.toSMulZeroClass R M
                                  (@AddMonoid.toAddZeroClass M
                                    (@SubNegMonoid.toAddMonoid M
                                      (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))
                                  (@DistribMulAction.toDistribSMul R M
                                    (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                                    (@SubNegMonoid.toAddMonoid M
                                      (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3)))
                                    (@Module.toDistribMulAction R M
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                      (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))] →
                          @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                              (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 →
                            @Submodule R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
                              (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@AddCommGroup.toAddCommMonoid M inst_3) inst_4) :=
    fun {R : Type u_1} [inst : CommRing R] {G : Type u_2} [inst_1 : Group G] [inst_2 : TopologicalSpace G] {M : Type u_3}
        [inst_3 : AddCommGroup M]
        [inst_4 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_3)]
        [inst_5 : TopologicalSpace M] [inst_6 : @IsTopologicalAddGroup M inst_5 (@AddCommGroup.toAddGroup M inst_3)]
        [inst_7 :
          @ContinuousConstSMul R M inst_5
            (@SMulZeroClass.toSMul R M
              (@AddZero.toZero M
                (@AddZeroClass.toAddZero M
                  (@AddMonoid.toAddZeroClass M
                    (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))))
              (@DistribSMul.toSMulZeroClass R M
                (@AddMonoid.toAddZeroClass M
                  (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3))))
                (@DistribMulAction.toDistribSMul R M
                  (@Semiring.toMonoid R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))
                  (@SubNegMonoid.toAddMonoid M (@AddGroup.toSubNegMonoid M (@AddCommGroup.toAddGroup M inst_3)))
                  (@Module.toDistribMulAction R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@AddCommGroup.toAddCommMonoid M inst_3) inst_4))))]
        (rho :
          @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4) ↦
      @Submodule.mk R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)
        (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
        (@AddSubmonoid.mk (G → M)
          (@AddMonoid.toAddZeroClass (G → M)
            (@AddCommMonoid.toAddMonoid (G → M)
              (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))
          (@AddSubsemigroup.mk (G → M)
            (@AddZero.toAdd (G → M)
              (@AddZeroClass.toAddZero (G → M)
                (@AddMonoid.toAddZeroClass (G → M)
                  (@AddCommMonoid.toAddMonoid (G → M)
                    (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_3)))))
            (@Set.ofPred (G → M) fun (f : G → M) ↦
              And (@Continuous G M inst_2 inst_5 f)
                (∀ (g h : G),
                  @Eq M
                    (f
                      (@HMul.hMul G G G
                        (@instHMul G
                          (@MulOne.toMul G
                            (@MulOneClass.toMulOne G
                              (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))))
                        g h))
                    (@HAdd.hAdd M M M
                      (@instHAdd M
                        (@AddCommMagma.toAdd M
                          (@AddCommSemigroup.toAddCommMagma M
                            (@AddCommMonoid.toAddCommSemigroup M (@AddCommGroup.toAddCommMonoid M inst_3)))))
                      (f g)
                      (@DFunLike.coe
                        (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                          M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                          inst_4)
                        M (fun (x : M) ↦ M)
                        (@LinearMap.instFunLike R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                          (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4 inst_4
                          (@RingHom.id R
                            (@Semiring.toNonAssocSemiring R
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))))
                        (@DFunLike.coe
                          (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                            (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))
                            (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)
                          G
                          (fun (x : G) ↦
                            @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                          (@MonoidHom.instFunLike G
                            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                              (@RingHom.id R
                                (@Semiring.toNonAssocSemiring R
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                              M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                              inst_4)
                            (@MulOneClass.toMulOne G
                              (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
                            (@MulOneClass.toMulOne
                              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                (@RingHom.id R
                                  (@Semiring.toNonAssocSemiring R
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3) inst_4
                                inst_4)
                              (@MulZeroOneClass.toMulOneClass
                                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                  (@RingHom.id R
                                    (@Semiring.toNonAssocSemiring R
                                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                  M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                  inst_4 inst_4)
                                (@instMulZeroOneClassOfSemiring
                                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@RingHom.id R
                                      (@Semiring.toNonAssocSemiring R
                                        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                                    M M (@AddCommGroup.toAddCommMonoid M inst_3) (@AddCommGroup.toAddCommMonoid M inst_3)
                                    inst_4 inst_4)
                                  (@Module.End.instSemiring R M
                                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                                    (@AddCommGroup.toAddCommMonoid M inst_3) inst_4)))))
                          rho g)
                        (f h)))))
            (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux2 R inst G inst_1 inst_2 M inst_3 inst_4 inst_5 inst_6 rho))
          (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux3 R inst G inst_1 inst_2 M inst_3 inst_4 inst_5 rho))
        (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux4 R inst G inst_1 inst_2 M inst_3 inst_4 inst_5 inst_7 rho)

private theorem UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux7.{u_1} :
    ∀ {R : Type u_1} [inst : CommRing R],
      @RingHomSurjective R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)))) := by
  intro R _
  exact ⟨Function.surjective_id⟩

noncomputable def UpperTheory.Reformulated.B.CoboundaryOfGenerator.d0.{u_1, u_2, u_3} :
    {R : Type u_1} →
      [inst : CommRing R] →
        {G : Type u_2} →
          [inst_1 : Group G] →
            {M : Type u_3} →
              [inst_2 : AddCommGroup M] →
                [inst_3 :
                    @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2)] →
                  @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2)
                      inst_3 →
                    @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M (G → M) (@AddCommGroup.toAddCommMonoid M inst_2)
                      (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_2) inst_3
                      (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3) :=
    fun {R : Type u_1} [inst : CommRing R] {G : Type u_2} [inst_1 : Group G] {M : Type u_3} [inst_2 : AddCommGroup M]
        [inst_3 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_2)]
        (rho :
          @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3) ↦
      @LinearMap.pi R M G (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 (fun (a : G) ↦ M)
        (fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_2) (fun (i : G) ↦ inst_3) fun (g : G) ↦
        @HSub.hSub
          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
          (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
            M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
          (@instHSub
            (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@RingHom.id R
                (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
              M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
            (@LinearMap.instSub R R M M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_2
              inst_3 inst_3
              (@RingHom.id R
                (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))))
          (@DFunLike.coe
            (@Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
              (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
            G
            (fun (x : G) ↦
              @LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@RingHom.id R
                  (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
            (@MonoidHom.instFunLike G
              (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                (@RingHom.id R
                  (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
              (@MulOneClass.toMulOne G
                (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1))))
              (@MulOneClass.toMulOne
                (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                  (@RingHom.id R
                    (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                  M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                (@MulZeroOneClass.toMulOneClass
                  (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                    (@RingHom.id R
                      (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                    M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                  (@instMulZeroOneClassOfSemiring
                    (@LinearMap R R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@RingHom.id R
                        (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
                      M M (@AddCommGroup.toAddCommMonoid M inst_2) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3 inst_3)
                    (@Module.End.instSemiring R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)))))
            rho g)
          (@LinearMap.id R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)

noncomputable def UpperTheory.Reformulated.B.CoboundaryOfGenerator.B1.{u_1, u_2, u_3} :
    {R : Type u_1} →
      [inst : CommRing R] →
        {G : Type u_2} →
          [inst_1 : Group G] →
            {M : Type u_3} →
              [inst_2 : AddCommGroup M] →
                [inst_3 :
                    @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@AddCommGroup.toAddCommMonoid M inst_2)] →
                  @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2)
                      inst_3 →
                    @Submodule R (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                      (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_2)
                      (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
                        (@AddCommGroup.toAddCommMonoid M inst_2) inst_3) :=
    fun {R : Type u_1} [inst : CommRing R] {G : Type u_2} [inst_1 : Group G] {M : Type u_3} [inst_2 : AddCommGroup M]
        [inst_3 :
          @_root_.Module R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@AddCommGroup.toAddCommMonoid M inst_2)]
        (rho :
          @Representation R G M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
            (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst_1)) (@AddCommGroup.toAddCommMonoid M inst_2) inst_3) ↦
      @LinearMap.range R R M (G → M) (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
        (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst)) (@AddCommGroup.toAddCommMonoid M inst_2)
        (@Pi.addCommMonoid G (fun (a : G) ↦ M) fun (i : G) ↦ @AddCommGroup.toAddCommMonoid M inst_2) inst_3
        (@Pi.Function.module G R M (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))
          (@AddCommGroup.toAddCommMonoid M inst_2) inst_3)
        (@RingHom.id R (@Semiring.toNonAssocSemiring R (@CommSemiring.toSemiring R (@CommRing.toCommSemiring R inst))))
        (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.p2mPrivateOriginal_aux7 R inst) (@UpperTheory.Reformulated.B.CoboundaryOfGenerator.d0 R inst G inst_1 M inst_2 inst_3 rho)


