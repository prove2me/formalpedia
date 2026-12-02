-- Prove2me | Definitions.hex_cb.hex_7b.Def_PlnD000
-- name    : PlnD000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-02T08:46:05.224014+00:00
-- url     : https://prove2.me/theorems/cb7bbbf4-fa68-5532-8cfc-ebe07293c118
-- title:
--   Definitions bundle PlnD000
-- statement:
--   A definitions bundle of the split of the formal proof of `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel` and `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, carved for this platform from the Lean development *Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false))* by the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676). The declarations and their proofs are that development's. It formalizes the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 400 declarations of that development: 324 definitions, 30 inductive types or structures, 1 instance and 45 theorems. The definitions and types are `AesGcmAllFw.CpuHas`, `AesGcmAllFw.Done`, `AesGcmAllFw.Gate`, `AesGcmAllFw.P`, `AesGcmAllFw.Reach`, `AesGcmAllFw.Readable`, `AesGcmAllFw.Slice`, `AesGcmAllFw.hi`, `AesGcmAllFw.lo`, `AesGcmAllFw.mkS`, `AesGcmAllFw.pm`, `AesGcmAllFw.rev64`, `AesGcmAllFw.revD`, `AesGcmAllFw.upd`, `AesGcmGh.G`, `AesGcmGh.K`, `AesGcmGh.Pgcm`, `AesGcmGh.Rc`, `AesGcmGh.c64`, `AesGcmGh.phi`, `AesGcmGh.poly`, `AesGcmGh.polyOf`, `AesGcmGh.vstep`, `AesGcmGh.ι`, `AesGcmKdec.L16`, `AesGcmKdec.accH`, `AesGcmKdec.accL`, `AesGcmKdec.accM`, `AesGcmKdec.addTop`, `AesGcmKdec.aesePerm`, `AesGcmKdec.aggSum`, `AesGcmKdec.bswap32`, `AesGcmKdec.mcByte`, `AesGcmKdec.red8`, `AesGcmKdec.rev32q`, `AesGcmKdec.swap64`, `AesGcmKdec.wst`, `AesGcmPlain.Acc`, `AesGcmPlain.AtEnd`, `AesGcmPlain.AtPro` and 314 more.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `D128.D128C1Chain`, `D128.D128C1Regs`, `D128.D128C2Chain`, `D128.D128C2Regs`, `D128.D128C3Chain`, `D128.D128C3Regs`, `D128.D128F1Chain`, `D128.D128F1Regs`, `D128.D128F2Chain`, `D128.D128F2Regs`, `D128.D128FBChain`, `D128.D128FBRegs`, `D128.D128HeadChain`, `D128.D128HeadRegs`, `D128.D128L1Chain`, `D128.D128L1Regs`, `D128.D128L2Chain`, `D128.D128L2Regs`, `D128.D128LB1Chain`, `D128.D128LB1Regs`, `D128.D128LB2Chain`, `D128.D128LB2Regs`, `D128.D128T0Chain`, `D128.D128T0Regs`, `D128.D128T1Chain`, `D128.D128T1Regs`, `D128.D128T2Chain`, `D128.D128T2Regs`, `D128.D128T3Chain`, `D128.D128T3Regs`, `D128.HeadMath`, `D128.LB`, `D128.LBMath`, `D128.Loop`, `D128.Mid`, `D128.Step`, `D128.Tail`, `D128.TailAcc`, `D128.TailFin`, `D192.D192C1Chain`, `D192.D192C1Regs`, `D192.D192C2Chain`, `D192.D192C2Regs`, `D192.D192C3Chain`, `D192.D192C3Regs`, `D192.D192F1Chain`, `D192.D192F1Regs`, `D192.D192F2Chain`, `D192.D192F2Regs`, `D192.D192FBChain`, `D192.D192FBRegs`, `D192.D192HeadChain`, `D192.D192HeadRegs`, `D192.D192L1Chain`, `D192.D192L1Regs`, `D192.D192L2Chain`, `D192.D192L2Regs`, `D192.D192LB1Chain`, `D192.D192LB1Regs`, `D192.D192LB2Chain`, `D192.D192LB2Regs`, `D192.D192T0Chain`, `D192.D192T0Regs`, `D192.D192T1Chain`, `D192.D192T1Regs`, `D192.D192T2Chain`, `D192.D192T2Regs`, `D192.D192T3Chain`, `D192.D192T3Regs`, `D192.HeadMath`, `D192.LB`, `D192.LBMath`, `D192.Loop`, `D192.Mid`, `D192.Step`, `D192.Tail`, `D192.TailAcc`, `D192.TailFin`, `D256.D256C1Chain`, `D256.D256C1Regs`, `D256.D256C2Chain`, `D256.D256C2Regs`, `D256.D256C3Chain`, `D256.D256C3Regs`, `D256.D256F1Chain`, `D256.D256F1Regs`, `D256.D256F2Chain`, `D256.D256F2Regs`, `D256.D256FBChain`, `D256.D256FBRegs`, `D256.D256HeadChain`, `D256.D256HeadRegs`, `D256.D256L1Chain`, `D256.D256L1Regs`, `D256.D256L2Chain`, `D256.D256L2Regs`, `D256.D256LB1Chain`, `D256.D256LB1Regs`, `D256.D256LB2Chain`, `D256.D256LB2Regs`, `D256.D256T0Chain`, `D256.D256T0Regs`, `D256.D256T1Chain`, `D256.D256T1Regs`, `D256.D256T2Chain`, `D256.D256T2Regs`, `D256.D256T3Chain`, `D256.D256T3Regs`, `D256.HeadMath`, `D256.LB`, `D256.LBMath`, `D256.Loop`, `D256.Mid`, `D256.Step`, `D256.Tail`, `D256.TailAcc`, `D256.TailFin`, `EEnd`, `EGen`, `EGlue`, `EGlueMain`, `Fw.Call`, `Fw.Exec`, `Fw.Mem`, `Fw.MkS`, `Fw.Pieces`, `Fw.Port.Base`, `Fw.Port.Steps`, `Fw.Program`, `Fw.SepCore`, `Fw.Vec`, `Ghash.Field`, `Ghash.Math`, `Kdec.Base.Aes`, `Kdec.Base.Agg`, `Kdec.Base.Ctr`, `Ops`, `PBase`, `PCtrW`, `PEnds`, `PGlueBack`, `PGluePre`, `PInv`, `PMath`, `Run`, `Shl`, `Sym`, `V2Step`.
--
--   **Imports.** It imports the published bundles `Def_AesGcmDebianAll_Spec`, `Def_AesGcmDebian_Spec` and `Def_Arm64_ISA_Semantics`.
--
--   **Imported by** (directly, in this split): the statements `AesGcmAllFw.Reach.done_pd`, `AesGcmAllFw.canRead_slice_pd`, `AesGcmAllFw.hi_append_pd`, `AesGcmAllFw.hi_lo_self_pd`, `AesGcmAllFw.lo_append_pd`, `AesGcmPlain.D128F1Seg.x_keep_pd`, `AesGcmPlain.D128T0Seg.out_flags_pd`, `AesGcmPlain.D128T0Seg.out_mem_pd`, `AesGcmPlain.D128T0Seg.out_v5_pd`, `AesGcmPlain.D128T0Seg.out_v8_pd`, `AesGcmPlain.D128T0Seg.out_x0_pd`, `AesGcmPlain.D128T0Seg.out_x2_pd`, `AesGcmPlain.D128T0Seg.out_x5_pd`, `AesGcmPlain.D128T0Seg.out_x6_pd`, `AesGcmPlain.D128T0Seg.out_x7_pd`, `AesGcmPlain.D128T0Seg.v_keep_pd`, `AesGcmPlain.D128T0Seg.x_keep_pd`, `AesGcmPlain.D128T1Seg.out_flags_pd`, `AesGcmPlain.D128T1Seg.out_mem_pd`, `AesGcmPlain.D128T1Seg.out_v10_pd`, `AesGcmPlain.D128T1Seg.out_v11_pd`, `AesGcmPlain.D128T1Seg.out_v1_pd`, `AesGcmPlain.D128T1Seg.out_v2_pd`, `AesGcmPlain.D128T1Seg.out_v3_pd`, `AesGcmPlain.D128T1Seg.out_v5_pd`, `AesGcmPlain.D128T1Seg.out_v8_pd`, `AesGcmPlain.D128T1Seg.out_v9_pd`, `AesGcmPlain.D128T1Seg.out_x0_pd`, `AesGcmPlain.D128T1Seg.out_x12_pd`, `AesGcmPlain.D128T1Seg.out_x2_pd`, `AesGcmPlain.D128T1Seg.out_x5_pd`, `AesGcmPlain.D128T1Seg.out_x6_pd`, `AesGcmPlain.D128T1Seg.out_x7_pd`, `AesGcmPlain.D128T1Seg.v_keep_pd`, `AesGcmPlain.D128T1Seg.x_keep_pd`, `AesGcmPlain.D128T2Seg.out_flags_pd`, `AesGcmPlain.D128T2Seg.out_mem_pd`, `AesGcmPlain.D128T2Seg.out_v10_pd`, `AesGcmPlain.D128T2Seg.out_v11_pd`, `AesGcmPlain.D128T2Seg.out_v3_pd`, `AesGcmPlain.D128T2Seg.out_v5_pd`, `AesGcmPlain.D128T2Seg.out_v8_pd`, `AesGcmPlain.D128T2Seg.out_v9_pd`, `AesGcmPlain.D128T2Seg.out_x0_pd`, `AesGcmPlain.D128T2Seg.out_x12_pd`, `AesGcmPlain.D128T2Seg.out_x2_pd`, `AesGcmPlain.D128T2Seg.out_x6_pd`, `AesGcmPlain.D128T2Seg.out_x7_pd`, `AesGcmPlain.D128T2Seg.v_keep_pd`, `AesGcmPlain.D128T2Seg.x_keep_pd`, `AesGcmPlain.D128T3Seg.out_mem_pd`, `AesGcmPlain.D128T3Seg.out_v10_pd`, `AesGcmPlain.D128T3Seg.out_v11_pd`, `AesGcmPlain.D128T3Seg.out_v5_pd`, `AesGcmPlain.D128T3Seg.out_v8_pd`, `AesGcmPlain.D128T3Seg.out_v9_pd`, `AesGcmPlain.D128T3Seg.out_x0_pd`, `AesGcmPlain.D128T3Seg.out_x12_pd`, `AesGcmPlain.D128T3Seg.out_x2_pd`, `AesGcmPlain.D128T3Seg.out_x6_pd`, `AesGcmPlain.D128T3Seg.out_x7_pd`, `AesGcmPlain.D128T3Seg.v_keep_pd`, `AesGcmPlain.D128T3Seg.x_keep_pd`, `AesGcmPlain.D128.accHp_snoc_pd`, `AesGcmPlain.D128.accHp_zero_pd`, `AesGcmPlain.D128.accLp_snoc_pd`, `AesGcmPlain.D128.accLp_zero_pd`, `AesGcmPlain.D128.accMp_snoc_pd`, `AesGcmPlain.D128.accMp_zero_pd`, `AesGcmPlain.D128.br_7d8_pd`, `AesGcmPlain.D128.br_7f8_pd`, `AesGcmPlain.D128.br_808_pd`, `AesGcmPlain.D128.br_810_pd`, `AesGcmPlain.D128.c1_step_pd`, `AesGcmPlain.D128.c2_step_pd`, `AesGcmPlain.D128.c3_step_pd`, `AesGcmPlain.D128.d128_core_pd`, `AesGcmPlain.D128.fb_keep_pd`, `AesGcmPlain.D128.fb_step_pd`, `AesGcmPlain.D128.fin_ghash_pd`, `AesGcmPlain.D128.fin_rest_pd`, `AesGcmPlain.D128.fin_step_pd`, `AesGcmPlain.D128.hi_top_pd`, `AesGcmPlain.D128.hl_ghash_pd`, `AesGcmPlain.D128.hl_succ_pd`, `AesGcmPlain.D128.lane0_x_pd`, `AesGcmPlain.D128.lane1_x_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.loop_ghash_pd`, `AesGcmPlain.D128.mem_keptT_25_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D128.out_blk_pd`, `AesGcmPlain.D128.shlS_al_pd`, `AesGcmPlain.D128.sl_shl960_pd`, `AesGcmPlain.D128.tail_start_pd`, `AesGcmPlain.D128.tail_x5_pd`, `AesGcmPlain.D128.tc_start_pd`, `AesGcmPlain.D192F1Seg.x_keep_pd`, `AesGcmPlain.D192T0Seg.out_flags_pd`, `AesGcmPlain.D192T0Seg.out_mem_pd`, `AesGcmPlain.D192T0Seg.out_v5_pd`, `AesGcmPlain.D192T0Seg.out_v8_pd`, `AesGcmPlain.D192T0Seg.out_x0_pd`, `AesGcmPlain.D192T0Seg.out_x2_pd`, `AesGcmPlain.D192T0Seg.out_x5_pd`, `AesGcmPlain.D192T0Seg.out_x6_pd`, `AesGcmPlain.D192T0Seg.out_x7_pd`, `AesGcmPlain.D192T0Seg.v_keep_pd`, `AesGcmPlain.D192T0Seg.x_keep_pd`, `AesGcmPlain.D192T1Seg.out_flags_pd`, `AesGcmPlain.D192T1Seg.out_mem_pd`, `AesGcmPlain.D192T1Seg.out_v10_pd`, `AesGcmPlain.D192T1Seg.out_v11_pd`, `AesGcmPlain.D192T1Seg.out_v1_pd`, `AesGcmPlain.D192T1Seg.out_v2_pd`, `AesGcmPlain.D192T1Seg.out_v3_pd`, `AesGcmPlain.D192T1Seg.out_v5_pd`, `AesGcmPlain.D192T1Seg.out_v8_pd`, `AesGcmPlain.D192T1Seg.out_v9_pd`, `AesGcmPlain.D192T1Seg.out_x0_pd`, `AesGcmPlain.D192T1Seg.out_x12_pd`, `AesGcmPlain.D192T1Seg.out_x2_pd`, `AesGcmPlain.D192T1Seg.out_x5_pd`, `AesGcmPlain.D192T1Seg.out_x6_pd`, `AesGcmPlain.D192T1Seg.out_x7_pd`, `AesGcmPlain.D192T1Seg.v_keep_pd`, `AesGcmPlain.D192T1Seg.x_keep_pd`, `AesGcmPlain.D192T2Seg.out_flags_pd`, `AesGcmPlain.D192T2Seg.out_mem_pd`, `AesGcmPlain.D192T2Seg.out_v10_pd`, `AesGcmPlain.D192T2Seg.out_v11_pd`, `AesGcmPlain.D192T2Seg.out_v3_pd`, `AesGcmPlain.D192T2Seg.out_v5_pd`, `AesGcmPlain.D192T2Seg.out_v8_pd`, `AesGcmPlain.D192T2Seg.out_v9_pd`, `AesGcmPlain.D192T2Seg.out_x0_pd`, `AesGcmPlain.D192T2Seg.out_x12_pd`, `AesGcmPlain.D192T2Seg.out_x2_pd`, `AesGcmPlain.D192T2Seg.out_x6_pd`, `AesGcmPlain.D192T2Seg.out_x7_pd`, `AesGcmPlain.D192T2Seg.v_keep_pd`, `AesGcmPlain.D192T2Seg.x_keep_pd`, `AesGcmPlain.D192T3Seg.out_mem_pd`, `AesGcmPlain.D192T3Seg.out_v10_pd`, `AesGcmPlain.D192T3Seg.out_v11_pd`, `AesGcmPlain.D192T3Seg.out_v5_pd`, `AesGcmPlain.D192T3Seg.out_v8_pd`, `AesGcmPlain.D192T3Seg.out_v9_pd`, `AesGcmPlain.D192T3Seg.out_x0_pd`, `AesGcmPlain.D192T3Seg.out_x12_pd`, `AesGcmPlain.D192T3Seg.out_x2_pd`, `AesGcmPlain.D192T3Seg.out_x6_pd`, `AesGcmPlain.D192T3Seg.out_x7_pd`, `AesGcmPlain.D192T3Seg.v_keep_pd`, `AesGcmPlain.D192T3Seg.x_keep_pd`, `AesGcmPlain.D192.accHp_snoc_pd`, `AesGcmPlain.D192.accHp_zero_pd`, `AesGcmPlain.D192.accLp_snoc_pd`, `AesGcmPlain.D192.accLp_zero_pd`, `AesGcmPlain.D192.accMp_snoc_pd`, `AesGcmPlain.D192.accMp_zero_pd`, `AesGcmPlain.D192.br_89c_pd`, `AesGcmPlain.D192.br_8bc_pd`, `AesGcmPlain.D192.br_8cc_pd`, `AesGcmPlain.D192.br_8d4_pd`, `AesGcmPlain.D192.c1_step_pd`, `AesGcmPlain.D192.c2_step_pd`, `AesGcmPlain.D192.d192_core_pd`, `AesGcmPlain.D192.fb_step_pd`, `AesGcmPlain.D192.fin_ghash_pd`, `AesGcmPlain.D192.fin_rest_pd`, `AesGcmPlain.D192.fin_step_pd`, `AesGcmPlain.D192.hi_top_pd`, `AesGcmPlain.D192.hl_ghash_pd`, `AesGcmPlain.D192.hl_succ_pd`, `AesGcmPlain.D192.lane0_x_pd`, `AesGcmPlain.D192.lane1_x_pd`, `AesGcmPlain.D192.mem_keptT_25_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D192.out_blk_pd`, `AesGcmPlain.D192.shlS_al_pd`, `AesGcmPlain.D192.sl_shla30_pd`, `AesGcmPlain.D192.tail_run_pd`, `AesGcmPlain.D192.tail_start_pd`, `AesGcmPlain.D192.tail_x5_pd`, `AesGcmPlain.D192.tc_start_pd`, `AesGcmPlain.D256F1Seg.x_keep_pd`, `AesGcmPlain.D256T0Seg.out_flags_pd`, `AesGcmPlain.D256T0Seg.out_mem_pd`, `AesGcmPlain.D256T0Seg.out_v5_pd`, `AesGcmPlain.D256T0Seg.out_v8_pd`, `AesGcmPlain.D256T0Seg.out_x0_pd`, `AesGcmPlain.D256T0Seg.out_x2_pd`, `AesGcmPlain.D256T0Seg.out_x5_pd`, `AesGcmPlain.D256T0Seg.out_x6_pd`, `AesGcmPlain.D256T0Seg.out_x7_pd`, `AesGcmPlain.D256T0Seg.v_keep_pd`, `AesGcmPlain.D256T0Seg.x_keep_pd`, `AesGcmPlain.D256T1Seg.out_flags_pd`, `AesGcmPlain.D256T1Seg.out_mem_pd`, `AesGcmPlain.D256T1Seg.out_v10_pd`, `AesGcmPlain.D256T1Seg.out_v11_pd`, `AesGcmPlain.D256T1Seg.out_v1_pd`, `AesGcmPlain.D256T1Seg.out_v2_pd`, `AesGcmPlain.D256T1Seg.out_v3_pd`, `AesGcmPlain.D256T1Seg.out_v5_pd`, `AesGcmPlain.D256T1Seg.out_v8_pd`, `AesGcmPlain.D256T1Seg.out_v9_pd`, `AesGcmPlain.D256T1Seg.out_x0_pd`, `AesGcmPlain.D256T1Seg.out_x12_pd`, `AesGcmPlain.D256T1Seg.out_x2_pd`, `AesGcmPlain.D256T1Seg.out_x5_pd`, `AesGcmPlain.D256T1Seg.out_x6_pd`, `AesGcmPlain.D256T1Seg.out_x7_pd`, `AesGcmPlain.D256T1Seg.v_keep_pd`, `AesGcmPlain.D256T1Seg.x_keep_pd`, `AesGcmPlain.D256T2Seg.out_flags_pd`, `AesGcmPlain.D256T2Seg.out_mem_pd`, `AesGcmPlain.D256T2Seg.out_v10_pd`, `AesGcmPlain.D256T2Seg.out_v11_pd`, `AesGcmPlain.D256T2Seg.out_v3_pd`, `AesGcmPlain.D256T2Seg.out_v5_pd`, `AesGcmPlain.D256T2Seg.out_v8_pd`, `AesGcmPlain.D256T2Seg.out_v9_pd`, `AesGcmPlain.D256T2Seg.out_x0_pd`, `AesGcmPlain.D256T2Seg.out_x12_pd`, `AesGcmPlain.D256T2Seg.out_x2_pd`, `AesGcmPlain.D256T2Seg.out_x6_pd`, `AesGcmPlain.D256T2Seg.out_x7_pd`, `AesGcmPlain.D256T2Seg.v_keep_pd`, `AesGcmPlain.D256T2Seg.x_keep_pd`, `AesGcmPlain.D256T3Seg.out_mem_pd`, `AesGcmPlain.D256T3Seg.out_v10_pd`, `AesGcmPlain.D256T3Seg.out_v11_pd`, `AesGcmPlain.D256T3Seg.out_v5_pd`, `AesGcmPlain.D256T3Seg.out_v8_pd`, `AesGcmPlain.D256T3Seg.out_v9_pd`, `AesGcmPlain.D256T3Seg.out_x0_pd`, `AesGcmPlain.D256T3Seg.out_x12_pd`, `AesGcmPlain.D256T3Seg.out_x2_pd`, `AesGcmPlain.D256T3Seg.out_x6_pd`, `AesGcmPlain.D256T3Seg.out_x7_pd`, `AesGcmPlain.D256T3Seg.v_keep_pd`, `AesGcmPlain.D256T3Seg.x_keep_pd`, `AesGcmPlain.D256.accLp_snoc_pd`, `AesGcmPlain.D256.accMp_snoc_pd`, `AesGcmPlain.D256.br_968_pd`, `AesGcmPlain.D256.br_988_pd`, `AesGcmPlain.D256.br_998_pd`, `AesGcmPlain.D256.br_9a0_pd`, `AesGcmPlain.D256.c1_step_pd`, `AesGcmPlain.D256.c2_step_pd`, `AesGcmPlain.D256.d256_core_pd`, `AesGcmPlain.D256.fb_keep_pd`, `AesGcmPlain.D256.fb_step_pd`, `AesGcmPlain.D256.fin_ghash_pd`, `AesGcmPlain.D256.fin_rest_pd`, `AesGcmPlain.D256.fin_step_pd`, `AesGcmPlain.D256.hi_top_pd`, `AesGcmPlain.D256.hl_ghash_pd`, `AesGcmPlain.D256.lane0_x_pd`, `AesGcmPlain.D256.lane1_x_pd`, `AesGcmPlain.D256.loop_run_pd`, `AesGcmPlain.D256.mem_keptT_25_pd`, `AesGcmPlain.D256.mid_run_pd`, `AesGcmPlain.D256.out_blk_pd`, `AesGcmPlain.D256.sl_shlafc_pd`, `AesGcmPlain.D256.tail_run_pd`, `AesGcmPlain.D256.tail_start_pd`, `AesGcmPlain.D256.tail_x5_pd`, `AesGcmPlain.D256.tc_start_pd`, `AesGcmPlain.acc_step_pd`, `AesGcmPlain.aesPre_gctr_pd`, `AesGcmPlain.blkOf_bytes_pd`, `AesGcmPlain.cnt_pred_pd`, `AesGcmPlain.end_mem_pd`, `AesGcmPlain.ext8_self_pd`, `AesGcmPlain.memAt_wb_pd`, `AesGcmPlain.reachD128F1_pd`, `AesGcmPlain.reachD128F2_pd`, `AesGcmPlain.reachD128Head_pd`, `AesGcmPlain.reachD128T0_pd`, `AesGcmPlain.reachD128T1_pd`, `AesGcmPlain.reachD128T2_pd`, `AesGcmPlain.reachD128T3_pd`, `AesGcmPlain.reachD192F1_pd`, `AesGcmPlain.reachD192F2_pd`, `AesGcmPlain.reachD192Head_pd`, `AesGcmPlain.reachD192T0_pd`, `AesGcmPlain.reachD192T1_pd`, `AesGcmPlain.reachD192T2_pd`, `AesGcmPlain.reachD192T3_pd`, `AesGcmPlain.reachD256F1_pd`, `AesGcmPlain.reachD256F2_pd`, `AesGcmPlain.reachD256Head_pd`, `AesGcmPlain.reachD256T0_pd`, `AesGcmPlain.reachD256T1_pd`, `AesGcmPlain.reachD256T2_pd`, `AesGcmPlain.reachD256T3_pd`, `AesGcmPlain.reach_shl_pd`, `AesGcmPlain.rev64_rev64_pd` and `AesGcmPlain.wb_word_pd`; the proofs of `AesGcmAllFw.Reach.done_pd`, `AesGcmAllFw.canRead_slice_pd`, `AesGcmAllFw.hi_append_pd`, `AesGcmAllFw.hi_lo_self_pd`, `AesGcmAllFw.lo_append_pd`, `AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel`, `AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel`, `AesGcmPlain.D128F1Seg.x_keep_pd`, `AesGcmPlain.D128T0Seg.out_flags_pd`, `AesGcmPlain.D128T0Seg.out_mem_pd`, `AesGcmPlain.D128T0Seg.out_v5_pd`, `AesGcmPlain.D128T0Seg.out_v8_pd`, `AesGcmPlain.D128T0Seg.out_x0_pd`, `AesGcmPlain.D128T0Seg.out_x2_pd`, `AesGcmPlain.D128T0Seg.out_x5_pd`, `AesGcmPlain.D128T0Seg.out_x6_pd`, `AesGcmPlain.D128T0Seg.out_x7_pd`, `AesGcmPlain.D128T0Seg.v_keep_pd`, `AesGcmPlain.D128T0Seg.x_keep_pd`, `AesGcmPlain.D128T1Seg.out_flags_pd`, `AesGcmPlain.D128T1Seg.out_mem_pd`, `AesGcmPlain.D128T1Seg.out_v10_pd`, `AesGcmPlain.D128T1Seg.out_v11_pd`, `AesGcmPlain.D128T1Seg.out_v1_pd`, `AesGcmPlain.D128T1Seg.out_v2_pd`, `AesGcmPlain.D128T1Seg.out_v3_pd`, `AesGcmPlain.D128T1Seg.out_v5_pd`, `AesGcmPlain.D128T1Seg.out_v8_pd`, `AesGcmPlain.D128T1Seg.out_v9_pd`, `AesGcmPlain.D128T1Seg.out_x0_pd`, `AesGcmPlain.D128T1Seg.out_x12_pd`, `AesGcmPlain.D128T1Seg.out_x2_pd`, `AesGcmPlain.D128T1Seg.out_x5_pd`, `AesGcmPlain.D128T1Seg.out_x6_pd`, `AesGcmPlain.D128T1Seg.out_x7_pd`, `AesGcmPlain.D128T1Seg.v_keep_pd`, `AesGcmPlain.D128T1Seg.x_keep_pd`, `AesGcmPlain.D128T2Seg.out_flags_pd`, `AesGcmPlain.D128T2Seg.out_mem_pd`, `AesGcmPlain.D128T2Seg.out_v10_pd`, `AesGcmPlain.D128T2Seg.out_v11_pd`, `AesGcmPlain.D128T2Seg.out_v3_pd`, `AesGcmPlain.D128T2Seg.out_v5_pd`, `AesGcmPlain.D128T2Seg.out_v8_pd`, `AesGcmPlain.D128T2Seg.out_v9_pd`, `AesGcmPlain.D128T2Seg.out_x0_pd`, `AesGcmPlain.D128T2Seg.out_x12_pd`, `AesGcmPlain.D128T2Seg.out_x2_pd`, `AesGcmPlain.D128T2Seg.out_x6_pd`, `AesGcmPlain.D128T2Seg.out_x7_pd`, `AesGcmPlain.D128T2Seg.v_keep_pd`, `AesGcmPlain.D128T2Seg.x_keep_pd`, `AesGcmPlain.D128T3Seg.out_mem_pd`, `AesGcmPlain.D128T3Seg.out_v10_pd`, `AesGcmPlain.D128T3Seg.out_v11_pd`, `AesGcmPlain.D128T3Seg.out_v5_pd`, `AesGcmPlain.D128T3Seg.out_v8_pd`, `AesGcmPlain.D128T3Seg.out_v9_pd`, `AesGcmPlain.D128T3Seg.out_x0_pd`, `AesGcmPlain.D128T3Seg.out_x12_pd`, `AesGcmPlain.D128T3Seg.out_x2_pd`, `AesGcmPlain.D128T3Seg.out_x6_pd`, `AesGcmPlain.D128T3Seg.out_x7_pd`, `AesGcmPlain.D128T3Seg.v_keep_pd`, `AesGcmPlain.D128T3Seg.x_keep_pd`, `AesGcmPlain.D128.accHp_snoc_pd`, `AesGcmPlain.D128.accHp_zero_pd`, `AesGcmPlain.D128.accLp_snoc_pd`, `AesGcmPlain.D128.accLp_zero_pd`, `AesGcmPlain.D128.accMp_snoc_pd`, `AesGcmPlain.D128.accMp_zero_pd`, `AesGcmPlain.D128.br_7d8_pd`, `AesGcmPlain.D128.br_7f8_pd`, `AesGcmPlain.D128.br_808_pd`, `AesGcmPlain.D128.br_810_pd`, `AesGcmPlain.D128.c1_step_pd`, `AesGcmPlain.D128.c2_step_pd`, `AesGcmPlain.D128.c3_step_pd`, `AesGcmPlain.D128.d128_core_pd`, `AesGcmPlain.D128.fb_keep_pd`, `AesGcmPlain.D128.fb_step_pd`, `AesGcmPlain.D128.fin_ghash_pd`, `AesGcmPlain.D128.fin_rest_pd`, `AesGcmPlain.D128.fin_step_pd`, `AesGcmPlain.D128.hi_top_pd`, `AesGcmPlain.D128.hl_ghash_pd`, `AesGcmPlain.D128.hl_succ_pd`, `AesGcmPlain.D128.lane0_x_pd`, `AesGcmPlain.D128.lane1_x_pd`, `AesGcmPlain.D128.lb_step_pd`, `AesGcmPlain.D128.loop_ghash_pd`, `AesGcmPlain.D128.mem_keptT_25_pd`, `AesGcmPlain.D128.mid_run_pd`, `AesGcmPlain.D128.out_blk_pd`, `AesGcmPlain.D128.shlS_al_pd`, `AesGcmPlain.D128.sl_shl960_pd`, `AesGcmPlain.D128.stp_128_pd`, `AesGcmPlain.D128.tail_start_pd`, `AesGcmPlain.D128.tail_x5_pd`, `AesGcmPlain.D128.tc_start_pd`, `AesGcmPlain.D192F1Seg.x_keep_pd`, `AesGcmPlain.D192T0Seg.out_flags_pd`, `AesGcmPlain.D192T0Seg.out_mem_pd`, `AesGcmPlain.D192T0Seg.out_v5_pd`, `AesGcmPlain.D192T0Seg.out_v8_pd`, `AesGcmPlain.D192T0Seg.out_x0_pd`, `AesGcmPlain.D192T0Seg.out_x2_pd`, `AesGcmPlain.D192T0Seg.out_x5_pd`, `AesGcmPlain.D192T0Seg.out_x6_pd`, `AesGcmPlain.D192T0Seg.out_x7_pd`, `AesGcmPlain.D192T0Seg.v_keep_pd`, `AesGcmPlain.D192T0Seg.x_keep_pd`, `AesGcmPlain.D192T1Seg.out_flags_pd`, `AesGcmPlain.D192T1Seg.out_mem_pd`, `AesGcmPlain.D192T1Seg.out_v10_pd`, `AesGcmPlain.D192T1Seg.out_v11_pd`, `AesGcmPlain.D192T1Seg.out_v1_pd`, `AesGcmPlain.D192T1Seg.out_v2_pd`, `AesGcmPlain.D192T1Seg.out_v3_pd`, `AesGcmPlain.D192T1Seg.out_v5_pd`, `AesGcmPlain.D192T1Seg.out_v8_pd`, `AesGcmPlain.D192T1Seg.out_v9_pd`, `AesGcmPlain.D192T1Seg.out_x0_pd`, `AesGcmPlain.D192T1Seg.out_x12_pd`, `AesGcmPlain.D192T1Seg.out_x2_pd`, `AesGcmPlain.D192T1Seg.out_x5_pd`, `AesGcmPlain.D192T1Seg.out_x6_pd`, `AesGcmPlain.D192T1Seg.out_x7_pd`, `AesGcmPlain.D192T1Seg.v_keep_pd`, `AesGcmPlain.D192T1Seg.x_keep_pd`, `AesGcmPlain.D192T2Seg.out_flags_pd`, `AesGcmPlain.D192T2Seg.out_mem_pd`, `AesGcmPlain.D192T2Seg.out_v10_pd`, `AesGcmPlain.D192T2Seg.out_v11_pd`, `AesGcmPlain.D192T2Seg.out_v3_pd`, `AesGcmPlain.D192T2Seg.out_v5_pd`, `AesGcmPlain.D192T2Seg.out_v8_pd`, `AesGcmPlain.D192T2Seg.out_v9_pd`, `AesGcmPlain.D192T2Seg.out_x0_pd`, `AesGcmPlain.D192T2Seg.out_x12_pd`, `AesGcmPlain.D192T2Seg.out_x2_pd`, `AesGcmPlain.D192T2Seg.out_x6_pd`, `AesGcmPlain.D192T2Seg.out_x7_pd`, `AesGcmPlain.D192T2Seg.v_keep_pd`, `AesGcmPlain.D192T2Seg.x_keep_pd`, `AesGcmPlain.D192T3Seg.out_mem_pd`, `AesGcmPlain.D192T3Seg.out_v10_pd`, `AesGcmPlain.D192T3Seg.out_v11_pd`, `AesGcmPlain.D192T3Seg.out_v5_pd`, `AesGcmPlain.D192T3Seg.out_v8_pd`, `AesGcmPlain.D192T3Seg.out_v9_pd`, `AesGcmPlain.D192T3Seg.out_x0_pd`, `AesGcmPlain.D192T3Seg.out_x12_pd`, `AesGcmPlain.D192T3Seg.out_x2_pd`, `AesGcmPlain.D192T3Seg.out_x6_pd`, `AesGcmPlain.D192T3Seg.out_x7_pd`, `AesGcmPlain.D192T3Seg.v_keep_pd`, `AesGcmPlain.D192T3Seg.x_keep_pd`, `AesGcmPlain.D192.accHp_snoc_pd`, `AesGcmPlain.D192.accHp_zero_pd`, `AesGcmPlain.D192.accLp_snoc_pd`, `AesGcmPlain.D192.accLp_zero_pd`, `AesGcmPlain.D192.accMp_snoc_pd`, `AesGcmPlain.D192.accMp_zero_pd`, `AesGcmPlain.D192.br_89c_pd`, `AesGcmPlain.D192.br_8bc_pd`, `AesGcmPlain.D192.br_8cc_pd`, `AesGcmPlain.D192.br_8d4_pd`, `AesGcmPlain.D192.c1_step_pd`, `AesGcmPlain.D192.c2_step_pd`, `AesGcmPlain.D192.d192_core_pd`, `AesGcmPlain.D192.fb_step_pd`, `AesGcmPlain.D192.fin_ghash_pd`, `AesGcmPlain.D192.fin_rest_pd`, `AesGcmPlain.D192.fin_step_pd`, `AesGcmPlain.D192.hi_top_pd`, `AesGcmPlain.D192.hl_ghash_pd`, `AesGcmPlain.D192.hl_succ_pd`, `AesGcmPlain.D192.lane0_x_pd`, `AesGcmPlain.D192.lane1_x_pd`, `AesGcmPlain.D192.mem_keptT_25_pd`, `AesGcmPlain.D192.mid_run_pd`, `AesGcmPlain.D192.out_blk_pd`, `AesGcmPlain.D192.shlS_al_pd`, `AesGcmPlain.D192.sl_shla30_pd`, `AesGcmPlain.D192.stp_128_pd`, `AesGcmPlain.D192.tail_run_pd`, `AesGcmPlain.D192.tail_start_pd`, `AesGcmPlain.D192.tail_x5_pd`, `AesGcmPlain.D192.tc_start_pd`, `AesGcmPlain.D256F1Seg.x_keep_pd`, `AesGcmPlain.D256T0Seg.out_flags_pd`, `AesGcmPlain.D256T0Seg.out_mem_pd`, `AesGcmPlain.D256T0Seg.out_v5_pd`, `AesGcmPlain.D256T0Seg.out_v8_pd`, `AesGcmPlain.D256T0Seg.out_x0_pd`, `AesGcmPlain.D256T0Seg.out_x2_pd`, `AesGcmPlain.D256T0Seg.out_x5_pd`, `AesGcmPlain.D256T0Seg.out_x6_pd`, `AesGcmPlain.D256T0Seg.out_x7_pd`, `AesGcmPlain.D256T0Seg.v_keep_pd`, `AesGcmPlain.D256T0Seg.x_keep_pd`, `AesGcmPlain.D256T1Seg.out_flags_pd`, `AesGcmPlain.D256T1Seg.out_mem_pd`, `AesGcmPlain.D256T1Seg.out_v10_pd`, `AesGcmPlain.D256T1Seg.out_v11_pd`, `AesGcmPlain.D256T1Seg.out_v1_pd`, `AesGcmPlain.D256T1Seg.out_v2_pd`, `AesGcmPlain.D256T1Seg.out_v3_pd`, `AesGcmPlain.D256T1Seg.out_v5_pd`, `AesGcmPlain.D256T1Seg.out_v8_pd`, `AesGcmPlain.D256T1Seg.out_v9_pd`, `AesGcmPlain.D256T1Seg.out_x0_pd`, `AesGcmPlain.D256T1Seg.out_x12_pd`, `AesGcmPlain.D256T1Seg.out_x2_pd`, `AesGcmPlain.D256T1Seg.out_x5_pd`, `AesGcmPlain.D256T1Seg.out_x6_pd`, `AesGcmPlain.D256T1Seg.out_x7_pd`, `AesGcmPlain.D256T1Seg.v_keep_pd`, `AesGcmPlain.D256T1Seg.x_keep_pd`, `AesGcmPlain.D256T2Seg.out_flags_pd`, `AesGcmPlain.D256T2Seg.out_mem_pd`, `AesGcmPlain.D256T2Seg.out_v10_pd`, `AesGcmPlain.D256T2Seg.out_v11_pd`, `AesGcmPlain.D256T2Seg.out_v3_pd`, `AesGcmPlain.D256T2Seg.out_v5_pd`, `AesGcmPlain.D256T2Seg.out_v8_pd`, `AesGcmPlain.D256T2Seg.out_v9_pd`, `AesGcmPlain.D256T2Seg.out_x0_pd`, `AesGcmPlain.D256T2Seg.out_x12_pd`, `AesGcmPlain.D256T2Seg.out_x2_pd`, `AesGcmPlain.D256T2Seg.out_x6_pd`, `AesGcmPlain.D256T2Seg.out_x7_pd`, `AesGcmPlain.D256T2Seg.v_keep_pd`, `AesGcmPlain.D256T2Seg.x_keep_pd`, `AesGcmPlain.D256T3Seg.out_mem_pd`, `AesGcmPlain.D256T3Seg.out_v10_pd`, `AesGcmPlain.D256T3Seg.out_v11_pd`, `AesGcmPlain.D256T3Seg.out_v5_pd`, `AesGcmPlain.D256T3Seg.out_v8_pd`, `AesGcmPlain.D256T3Seg.out_v9_pd`, `AesGcmPlain.D256T3Seg.out_x0_pd`, `AesGcmPlain.D256T3Seg.out_x12_pd`, `AesGcmPlain.D256T3Seg.out_x2_pd`, `AesGcmPlain.D256T3Seg.out_x6_pd`, `AesGcmPlain.D256T3Seg.out_x7_pd`, `AesGcmPlain.D256T3Seg.v_keep_pd`, `AesGcmPlain.D256T3Seg.x_keep_pd`, `AesGcmPlain.D256.accLp_snoc_pd`, `AesGcmPlain.D256.accMp_snoc_pd`, `AesGcmPlain.D256.br_968_pd`, `AesGcmPlain.D256.br_988_pd`, `AesGcmPlain.D256.br_998_pd`, `AesGcmPlain.D256.br_9a0_pd`, `AesGcmPlain.D256.c1_step_pd`, `AesGcmPlain.D256.c2_step_pd`, `AesGcmPlain.D256.d256_core_pd`, `AesGcmPlain.D256.fb_keep_pd`, `AesGcmPlain.D256.fb_step_pd`, `AesGcmPlain.D256.fin_ghash_pd`, `AesGcmPlain.D256.fin_rest_pd`, `AesGcmPlain.D256.fin_step_pd`, `AesGcmPlain.D256.hi_top_pd`, `AesGcmPlain.D256.hl_ghash_pd`, `AesGcmPlain.D256.lane0_x_pd`, `AesGcmPlain.D256.lane1_x_pd`, `AesGcmPlain.D256.loop_run_pd`, `AesGcmPlain.D256.mem_keptT_25_pd`, `AesGcmPlain.D256.mid_run_pd`, `AesGcmPlain.D256.out_blk_pd`, `AesGcmPlain.D256.sl_shlafc_pd`, `AesGcmPlain.D256.tail_run_pd`, `AesGcmPlain.D256.tail_start_pd`, `AesGcmPlain.D256.tail_x5_pd`, `AesGcmPlain.D256.tc_start_pd`, `AesGcmPlain.acc_step_pd`, `AesGcmPlain.aesPre_gctr_pd`, `AesGcmPlain.blkOf_bytes_pd`, `AesGcmPlain.cnt_pred_pd`, `AesGcmPlain.end_mem_pd`, `AesGcmPlain.ext8_self_pd`, `AesGcmPlain.memAt_wb_pd`, `AesGcmPlain.reachD128F1_pd`, `AesGcmPlain.reachD128F2_pd`, `AesGcmPlain.reachD128Head_pd`, `AesGcmPlain.reachD128T0_pd`, `AesGcmPlain.reachD128T1_pd`, `AesGcmPlain.reachD128T2_pd`, `AesGcmPlain.reachD128T3_pd`, `AesGcmPlain.reachD192F1_pd`, `AesGcmPlain.reachD192F2_pd`, `AesGcmPlain.reachD192Head_pd`, `AesGcmPlain.reachD192T0_pd`, `AesGcmPlain.reachD192T1_pd`, `AesGcmPlain.reachD192T2_pd`, `AesGcmPlain.reachD192T3_pd`, `AesGcmPlain.reachD256F1_pd`, `AesGcmPlain.reachD256F2_pd`, `AesGcmPlain.reachD256Head_pd`, `AesGcmPlain.reachD256T0_pd`, `AesGcmPlain.reachD256T1_pd`, `AesGcmPlain.reachD256T2_pd`, `AesGcmPlain.reachD256T3_pd`, `AesGcmPlain.reach_shl_pd`, `AesGcmPlain.rev64_rev64_pd` and `AesGcmPlain.wb_word_pd`.
-- source:
--   the submitter, written with Claude (machine walk on the shared plain-kernel toolkit written with the encrypt-kernel batch q676), Machine-code proofs of the AArch64 decrypt kernels aes_gcm_dec_{128,192,256}_kernel (plain aes-gcm-armv8_64, Debian OpenSSL 3.5.9 libcrypto.a, eleven-object library) against their AES-GCM bulk contracts on semantics v2 (onCpu ReqAesPmull (kernelSpecF 112 {16,24,32} false)); after the milestones AesGcmDebianAll.publicOk_aes_gcm_dec_{128,192,256}_kernel of the prove2.me mission Debian OpenSSL 3.5.9 AArch64 AES-GCM on every CPU; definitions carved from that development

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.SepCore
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

end Heap


end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

end Heap

/-! ## Memory facts about `write8` -/

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

/-! ## The environment -/

/-! ## Hooks -/

/-! ## Fetch -/

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

def isMem : Instr → Bool
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .simdLdSt1Multi .. => true
  | .ldp .. | .stp .. | .str .. => true
  | _ => false

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | .ldp .W64 false rt1 rt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeReg64 rt1 (s.mem.read64 (evalAddrMode s addr).1)).writeReg64 rt2
      (s.mem.read64 ((evalAddrMode s addr).1 + 8#64))).advancePC
  | .stp .W64 rt1 rt2 addr =>
    (wbk (s.setMem ((s.mem.write64 (evalAddrMode s addr).1 (s.readReg64 rt1)).write64
      ((evalAddrMode s addr).1 + 8#64) (s.readReg64 rt2))) (evalAddrMode s addr).2).advancePC
  | .str .W32 rt addr =>
    (wbk (s.setMem (s.mem.writeSized .W32 (evalAddrMode s addr).1 (s.readReg64 rt)))
      (evalAddrMode s addr).2).advancePC
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | .ldp .W64 false _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 8 = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + 8#64) 8 = true
  | .stp .W64 _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 8 = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + 8#64) 8 = true
  | .str .W32 _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 4 = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

/-- The capability bits the kernels use (`checks/logs/func-report.txt`). -/
abbrev kbits : List V2.HwcapBit :=
  [V2.Hwcap.FP, V2.Hwcap.ASIMD, V2.Hwcap.AES, V2.Hwcap.PMULL]

def noMidr : Instr → Bool
  | .sysReg true r _ => r != V2.midrSysReg
  | _ => true

/-- Every instruction of `is` needs only `kbits` and is not the `MIDR_EL1` read. -/
def gateOk (is : List Instr) : Bool :=
  is.all fun i => (V2.baseReqs i).all (fun b => decide (b ∈ kbits)) && noMidr i

def chain (Q : State → Prop) : List Instr → State → Prop
  | [], s => Q s
  | i :: is, s => Ok i s ∧ chain Q is (eff i s)

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

/-- The state after running a block. -/
def runI (is : List Instr) (s : State) : State := is.foldl (fun s i => eff i s) s

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

structure Acc where
  base : Option (BitVec 5)
  off : Nat
  len : Nat
  wr : Bool

def baseVal (s : State) : Option (BitVec 5) → BitVec 64
  | some n => s.regs.regs n
  | none => s.sp

def Perm0 (s0 : State) (a : Acc) : Prop :=
  if a.wr then s0.mem.canWrite (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true
  else s0.mem.canRead (baseVal s0 a.base + BitVec.ofNat 64 a.off) a.len = true

/-- `s` relates to the entry state `s0`: base register `n ∈ B` has advanced by `d n`. -/
structure Rel (B : List (BitVec 5)) (s0 : State) (d : BitVec 5 → Nat) (s : State) : Prop where
  regs : ∀ n ∈ B, s.regs.regs n = s0.regs.regs n + BitVec.ofNat 64 (d n)
  sp : s.sp = s0.sp
  al : s.spAligned = true
  mono : Mono s0.mem s.mem

def One (B : List (BitVec 5)) (i : Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) : Prop :=
  ∀ s0 s : State, Rel B s0 d s → (∀ a ∈ acc, Perm0 s0 a) → Ok i s ∧ Rel B s0 d' (eff i s)

def Sim (B : List (BitVec 5)) : List Instr → (BitVec 5 → Nat) → (BitVec 5 → Nat) → List Acc → Prop
  | [], d, d', acc => d = d' ∧ acc = []
  | i :: is, d, d', acc => ∃ d1 a1 a2, One B i d d1 a1 ∧ Sim B is d1 d' a2 ∧ acc = a1 ++ a2

/-- The `n` bytes at `b` may be read. -/
def Rd (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canRead (b + BitVec.ofNat 64 k) len = true

/-- The `n` bytes at `b` may be written. -/
def Wr (m : Memory) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ k len : Nat, k + len ≤ n → m.canWrite (b + BitVec.ofNat 64 k) len = true

/-! ## The plain kernels' extra shapes -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128C1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128C1`, function
offsets 0x89c to 0x8e8 of `aes_gcm_dec_128_kernel` (text offset 20300). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128C1 : List (BitVec 32) := [1310722212#32, 1289711621#32, 1848122500#32, 1578632342#32, 1847794848#32, 774119126#32, 2827033670#32, 1309162502#32, 1310211079#32, 1847068374#32, 250470549#32, 1324212372#32, 1324409558#32, 251716616#32, 1848974699#32, 1848909097#32, 3389915367#32, 3389849798#32, 1849040202#32]
def iD128C1 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x0a#5 0x0a#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 AesGcmAllFw

def aese (k x : BitVec 128) : BitVec 128 := evalAesOp .AESE x k
def mc (y : BitVec 128) : BitVec 128 := evalAesOp .AESMC y y
/-- One full round: `AESE` then `AESMC`. -/
def rnd (k x : BitVec 128) : BitVec 128 := mc (aese k x)
def pmull (a b : BitVec 128) : BitVec 128 := evalPmull false true a b
def pmull2 (a b : BitVec 128) : BitVec 128 := evalPmull true true a b
/-- `REV32 .16b`. -/
def rev32s (vn : BitVec 128) : BitVec 128 :=
  let esize := 8 <<< (0#2).toNat
  let subLanes := 32 / esize
  let revWord (w : BitVec 32) : BitVec 32 := Id.run do
    let mut acc : BitVec 32 := 0#32
    let m32 : BitVec 64 := (1#64 <<< esize) - 1#64
    for i in [0:subLanes] do
      let elem := (w >>> (i * esize)) &&& (m32.truncate 32)
      acc := acc ||| (elem <<< ((subLanes - 1 - i) * esize))
    return acc
  let w0 := revWord (vn.extractLsb' 0 32)
  let w1 := revWord (vn.extractLsb' 32 32)
  let w2 := revWord (vn.extractLsb' 64 32)
  let w3 := revWord (vn.extractLsb' 96 32)
  w3 ++ w2 ++ w1 ++ w0
/-- `ADD .4s`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 := zipSimdLanes true 32 vn vm (fun a b => a + b)
/-- `EXT #8`. -/
def ext8 (vn vm : BitVec 128) : BitVec 128 := ((vm ++ vn) >>> (8 * 8)).truncate 128
/-- `TRN1`/`TRN2 .2d` (`part` = 0, 1). -/
def trn (part : Nat) (vn vm : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for p in [0:1] do
      acc := acc ||| (getSimdLane vn 64 (2 * p + part) <<< ((2 * p) * 64))
      acc := acc ||| (getSimdLane vm 64 (2 * p + part) <<< ((2 * p + 1) * 64))
    return acc

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.Sym
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmPlain.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmPlain

/-- Insert the 64-bit lane `e` (low bits) at lane `i`. -/
def setLane (d : BitVec 128) (i : Nat) (e : BitVec 128) : BitVec 128 :=
  (d &&& ~~~(((1#128 <<< 64) - 1#128) <<< (i * 64))) ||| (e <<< (i * 64))

/-- `BIF`: keep `d` where `m` is set, take `n` elsewhere. -/
def vbif (d n m : BitVec 128) : BitVec 128 := d ^^^ ((d ^^^ n) &&& ~~~m)

/-- `EOR` on the low halves (`.8b`). -/
def xor8 (a b : BitVec 128) : BitVec 128 := ((a ^^^ b).truncate 64).zeroExtend 128

/-- Lane-wise 32-bit subtraction. -/
def sub4s (vn vm : BitVec 128) : BitVec 128 :=
  Arm64.zipSimdLanes true 32 vn vm (fun a b => a - b)

/-- Zero-extend the low 32 bits. -/
def zw (x : BitVec 64) : BitVec 64 := (x.truncate 32).zeroExtend 64
/-- `REV Wd, Wn`. -/
def revW (x : BitVec 64) : BitVec 64 := zw (zw (Arm64.rev32_64 (zw x)))
/-- `ADD Wd, Wn, #imm`. -/
def addW (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  zw ((Arm64.AddWithCarry32 (x.truncate 32) ((imm.zeroExtend 64).truncate 32) false).1.zeroExtend 64)
/-- `SUB Wd, Wn, #imm`. -/
def subW (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  zw ((Arm64.AddWithCarry32 (x.truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).1.zeroExtend 64)
/-- `MOVI Vd.8B, #0xc2`. -/
def c2c2 : BitVec 128 := (0xc2c2c2c2c2c2c2c2#64).zeroExtend 128

namespace T

open Arm64 AesGcmAllFw

/-- `CSEL` after `CMP x, y`. -/
def csel64 (c : Arm64.CondCode) (x y a b : BitVec 64) : BitVec 64 :=
  if Arm64.ConditionHolds c (Arm64.AddWithCarry64 x (~~~y) true).2 = true then a else b

mutual
/-- 64-bit values. -/
inductive A where
  | reg (n : BitVec 5)
  | sp
  | lit (v : BitVec 64)
  | add (a : A) (off : BitVec 64)
  | addr (a b : A)
  | sub (a b : A)
  | and (a b : A)
  | lsr (a : A) (k : Nat)
  | lsrv (a b : A)
  | csel (c : CondCode) (x y a b : A)
  | xor (a b : A)
  | bic (a b : A)
  | orl (a b : A) (k : Nat)
  | w32 (a : A)
  | revw (a : A)
  | addw (a : A) (imm : BitVec 12)
  | subw (a : A) (imm : BitVec 12)
  | ld (m : M) (a : A)
  | lane (e : E) (j : Nat)
/-- 128-bit values. -/
inductive E where
  | v (j : BitVec 5)
  | zero
  | aese (k x : E)
  | mc (y : E)
  | pmull (a b : E)
  | pmull2 (a b : E)
  | xor (a b : E)
  | xor8 (a b : E)
  | xor3 (a b c : E)
  | or (a b : E)
  | and (a b : E)
  | bif (d n m : E)
  | add4s (a b : E)
  | sub4s (a b : E)
  | rev64 (a : E)
  | rev32 (a : E)
  | ext8 (a b : E)
  | trn (p : Nat) (a b : E)
  | insX (i : Nat) (x : A) (d : E)
  | insE (i j : Nat) (n d : E)
  | q (m : M) (a : A)
  | d (m : M) (a : A)
  | fmovD (a : A)
  | fmovHi (a : A) (d : E)
  | dupHi (e : E)
  | lit (v : BitVec 128)
/-- Memories. -/
inductive M where
  | init
  | w128 (m : M) (a : A) (v : E)
  | w64 (m : M) (a : A) (x : A)
  | w32 (m : M) (a : A) (x : A)
end

deriving instance DecidableEq for A, E, M

mutual
def A.den (s : State) : A → BitVec 64
  | .reg n => s.regs.regs n
  | .sp => s.sp
  | .lit v => v
  | .add a off => a.den s + off
  | .addr a b => a.den s + b.den s
  | .sub a b => a.den s - b.den s
  | .and a b => a.den s &&& b.den s
  | .lsr a k => a.den s >>> k
  | .lsrv a b => a.den s >>> ((b.den s).toNat % 64)
  | .csel c x y a b => csel64 c (x.den s) (y.den s) (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .bic a b => a.den s &&& ~~~(b.den s)
  | .orl a b k => a.den s ||| (b.den s <<< k)
  | .w32 a => zw (a.den s)
  | .revw a => revW (a.den s)
  | .addw a imm => addW (a.den s) imm
  | .subw a imm => subW (a.den s) imm
  | .ld m a => (m.den s).read64 (a.den s)
  | .lane e j => (getSimdLane (e.den s) 64 j).truncate 64
def E.den (s : State) : E → BitVec 128
  | .v j => s.vregs.regs j
  | .zero => 0#128
  | .aese k x => AesGcmPlain.aese (k.den s) (x.den s)
  | .mc y => AesGcmPlain.mc (y.den s)
  | .pmull a b => AesGcmPlain.pmull (a.den s) (b.den s)
  | .pmull2 a b => AesGcmPlain.pmull2 (a.den s) (b.den s)
  | .xor a b => a.den s ^^^ b.den s
  | .xor8 a b => AesGcmPlain.xor8 (a.den s) (b.den s)
  | .xor3 a b c => a.den s ^^^ b.den s ^^^ c.den s
  | .or a b => a.den s ||| b.den s
  | .and a b => a.den s &&& b.den s
  | .bif d n m => AesGcmPlain.vbif (d.den s) (n.den s) (m.den s)
  | .add4s a b => AesGcmPlain.add4s (a.den s) (b.den s)
  | .sub4s a b => AesGcmPlain.sub4s (a.den s) (b.den s)
  | .rev64 a => AesGcmAllFw.rev64 (a.den s)
  | .rev32 a => AesGcmPlain.rev32s (a.den s)
  | .ext8 a b => AesGcmPlain.ext8 (a.den s) (b.den s)
  | .trn p a b => AesGcmPlain.trn p (a.den s) (b.den s)
  | .insX i x d => setLane (d.den s) i (((x.den s).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))
  | .insE i j n d => setLane (d.den s) i (getSimdLane (n.den s) 64 j)
  | .q m a => (m.den s).read128 (a.den s)
  | .d m a => (m.den s).readSimdSized .D64 (a.den s)
  | .fmovD a => (a.den s).zeroExtend 128
  | .fmovHi a d => a.den s ++ (d.den s).truncate 64
  | .dupHi e => evalSimdDupScalar 24#5 (e.den s)
  | .lit v => v
def M.den (s : State) : M → Memory
  | .init => s.mem
  | .w128 m a v => (m.den s).write128 (a.den s) (v.den s)
  | .w64 m a x => (m.den s).write64 (a.den s) (x.den s)
  | .w32 m a x => (m.den s).writeSized .W32 (a.den s) (x.den s)
end

structure SSt where
  v : BitVec 5 → E
  x : BitVec 5 → A
  m : M
  /-- operands of the last `SUBS`, if any -/
  f : Option (A × A)

def init : SSt := ⟨.v, .reg, .init, none⟩

def flagsDen (s : State) : Option (A × A) → PState
  | none => s.pstate
  | some (a, b) => (AddWithCarry64 (a.den s) (~~~(b.den s)) true).2

def SSt.setV (σ : SSt) (d : BitVec 5) (e : E) : SSt := { σ with v := upd σ.v d e }
def SSt.setX (σ : SSt) (n : BitVec 5) (a : A) : SSt := { σ with x := upd σ.x n a }

/-- Part 1 of `sstep`. -/
def sstepA (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .aes .AESE d n => some (σ.setV d (.aese (σ.v n) (σ.v d)))
  | .aes .AESMC d n => if d = n then some (σ.setV d (.mc (σ.v n))) else none
  | .simdPmull false true m n d => some (σ.setV d (.pmull (σ.v n) (σ.v m)))
  | .simdPmull true true m n d => some (σ.setV d (.pmull2 (σ.v n) (σ.v m)))
  | .cryptoSha3FourReg false m a n d => some (σ.setV d (.xor3 (σ.v n) (σ.v m) (σ.v a)))
  | .simdThreeSame true true 0#2 m 3#5 n d => some (σ.setV d (.xor (σ.v n) (σ.v m)))
  | .simdThreeSame false true 0#2 m 3#5 n d => some (σ.setV d (.xor8 (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 3#5 n d => some (σ.setV d (.or (σ.v n) (σ.v m)))
  | .simdThreeSame true false 0#2 m 3#5 n d => some (σ.setV d (.and (σ.v n) (σ.v m)))
  | .simdThreeSame true true 3#2 m 3#5 n d => some (σ.setV d (.bif (σ.v d) (σ.v n) (σ.v m)))
  | .simdThreeSame true false 2#2 m 16#5 n d => some (σ.setV d (.add4s (σ.v n) (σ.v m)))
  | .simdThreeSame true true 2#2 m 16#5 n d => some (σ.setV d (.sub4s (σ.v n) (σ.v m)))
  | .simdTwoRegMisc true false 0#2 0#5 n d => some (σ.setV d (.rev64 (σ.v n)))
  | .simdTwoRegMisc true true 0#2 0#5 n d => some (σ.setV d (.rev32 (σ.v n)))
  | .simdExt true m 8#4 n d => some (σ.setV d (.ext8 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 2#3 n d => some (σ.setV d (.trn 0 (σ.v n) (σ.v m)))
  | .simdPermute true 3#2 m 6#3 n d => some (σ.setV d (.trn 1 (σ.v n) (σ.v m)))
  | .simdImmShift true false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdImmShift false false 0#4 0#3 28#5 0#5 d => some (σ.setV d .zero)
  | .simdInsDup true false 24#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 1 (σ.x n) (σ.v d)))
  | .simdInsDup true false 8#5 3#4 n d =>
    if n = 31#5 then none else some (σ.setV d (.insX 0 (σ.x n) (σ.v d)))
  | .simdInsDup true true 8#5 8#4 n d => some (σ.setV d (.insE 0 1 (σ.v n) (σ.v d)))
  | .simdInsDup true true 24#5 0#4 n d => some (σ.setV d (.insE 1 0 (σ.v n) (σ.v d)))
  | .ldrSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (.add (σ.x n) off)))
  | .ldrSimd .D64 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some (σ.setV t (.d σ.m (.add (σ.x n) off)))
  | .ldrSimd .Q128 t (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setX n (.add (σ.x n) off)).setV t (.q σ.m (σ.x n)))
  | .strSimd .Q128 t (.Offset (.gpr n) off) =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (.add (σ.x n) off) (σ.v t) }
  | .ldpSimd .Q128 a b (.Offset (.gpr n) off) =>
    if n = 31#5 then none else
      some ((σ.setV a (.q σ.m (.add (σ.x n) off))).setV b (.q σ.m (.add (.add (σ.x n) off) 16#64)))
  | .ldpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setV a (.q σ.m (σ.x n))).setV b
        (.q σ.m (.add (σ.x n) 16#64)))
  | .stpSimd .Q128 a b (.PostIndex (.gpr n) off) =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v b) }).setX n
        (.add (σ.x n) off))
  | .simdLdSt1Multi true true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some (σ.setV t (.q σ.m (σ.x n)))
  | .simdLdSt1Multi false true _ 1 (.gpr n) false _ t =>
    if n = 31#5 then none else some { σ with m := .w128 σ.m (σ.x n) (σ.v t) }
  | .simdLdSt1Multi false true _ 1 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else
      some (({ σ with m := .w128 σ.m (σ.x n) (σ.v t) }).setX n (.add (σ.x n) 16#64))
  | .addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0 =>
    if n = 31#5 ∨ k = 31#5 then none else some { σ with f := some (σ.x n, σ.x k) }
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.addr (σ.x n) (σ.x k)))
  | .addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR 3 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      some (σ.setX d (.addr (σ.x n) (.lsr (σ.x k) 3)))
  | _ => none

/-- Part 2 of `sstep`. -/
def sstepB (i : Instr) (σ : SSt) : Option SSt :=
  match i with
  | .addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (σ.x n) (σ.x k)))
  | .addSubShift .W64 .SUB (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.sub (.lit 0#64) (σ.x k)))
  | .addSubImm .W64 .SUBS .xzr (.gpr n) imm false =>
    if n = 31#5 then none else some { σ with f := some (σ.x n, .lit (imm.zeroExtend 64)) }
  | .addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else
      some (σ.setX d (.sub (σ.x n) (.lit (imm.zeroExtend 64))))
  | .addSubImm .W64 .ADD (.gpr d) .sp imm false =>
    if d = 31#5 then none else some (σ.setX d (.add .sp (imm.zeroExtend 64)))
  | .logicalImm .W64 .AND (.gpr d) (.gpr n) mask =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.and (σ.x n) (.lit mask)))
  | .logicalShift .W64 .ORR (.gpr d) .xzr (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ k = 31#5 then none else some (σ.setX d (σ.x k))
  | .logicalShift .W64 .ORN (.gpr d) .xzr .xzr .LSL 0 =>
    if d = 31#5 then none else some (σ.setX d (.lit (~~~(0#64))))
  | .moveWide .W64 .MOVZ (.gpr d) imm k =>
    if d = 31#5 then none else some (σ.setX d (.lit ((imm.zeroExtend 64) <<< k)))
  | .dataProc2 .W64 .LSRV (.gpr d) (.gpr n) (.gpr k) =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.lsrv (σ.x n) (σ.x k)))
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (σ.x k)))
      | none => none
  | .condSelect .W64 .CSEL (.gpr d) (.gpr n) .xzr c =>
    if d = 31#5 ∨ n = 31#5 then none else
      match σ.f with
      | some (a, b) => some (σ.setX d (.csel c a b (σ.x n) (.lit 0#64)))
      | none => none
  | .logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.xor (σ.x n) (σ.x k)))
  | .logicalShift .W64 .AND (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.and (σ.x n) (σ.x k)))
  | .logicalShift .W64 .BIC (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 then none else some (σ.setX d (.bic (σ.x n) (σ.x k)))
  | .logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL a =>
    if d = 31#5 ∨ n = 31#5 ∨ k = 31#5 ∨ 64 ≤ a then none else some (σ.setX d (.orl (σ.x n) (σ.x k) a))
  | .logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0 =>
    if d = 31#5 ∨ n = 31#5 ∨ k ≠ n then none else some (σ.setX d (.w32 (σ.x n)))
  | .dataProc1 .W32 .REV (.gpr d) (.gpr n) =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.revw (σ.x n)))
  | .addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.addw (σ.x n) imm))
  | .addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.subw (σ.x n) imm))
  | .addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false =>
    if d = 31#5 ∨ n = 31#5 then none else some (σ.setX d (.add (σ.x n) (imm.zeroExtend 64)))
  | .bitfield .W64 .UBFM (.gpr d) (.gpr n) r 63 =>
    if d = 31#5 ∨ n = 31#5 ∨ 64 ≤ r then none else some (σ.setX d (.lsr (σ.x n) r))
  | .fmovGprVec true 1#2 0#2 7#3 n d =>
    if n = 31#5 then none else some (σ.setV d (.fmovD (σ.x n)))
  | .fmovGprVec true 2#2 1#2 7#3 n d =>
    if n = 31#5 then none else some (σ.setV d (.fmovHi (σ.x n) (σ.v d)))
  | .simdDupScalar 24#5 n d => some (σ.setV d (.dupHi (σ.v n)))
  | .simdImmShift false false 0#4 6#3 28#5 2#5 d => some (σ.setV d (.lit c2c2))
  | .simdInsDup true false 8#5 7#4 n d =>
    if d = 31#5 then none else some (σ.setX d (.lane (σ.v n) 0))
  | .simdInsDup true false 24#5 7#4 n d =>
    if d = 31#5 then none else some (σ.setX d (.lane (σ.v n) 1))
  | .ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off) =>
    if n = 31#5 ∨ a = 31#5 ∨ b = 31#5 then none else
      some ((σ.setX a (.ld σ.m (.add (σ.x n) off))).setX b (.ld σ.m (.add (.add (σ.x n) off) 8#64)))
  | .ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off) =>
    if n = 31#5 ∨ a = 31#5 ∨ b = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) off)).setX a (.ld σ.m (σ.x n))).setX b (.ld σ.m (.add (σ.x n) 8#64)))
  | .stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off) =>
    if n = 31#5 ∨ a = 31#5 ∨ b = 31#5 then none else
      some { σ with m := .w64 (.w64 σ.m (.add (σ.x n) off) (σ.x a)) (.add (.add (σ.x n) off) 8#64) (σ.x b) }
  | .stp .W64 (.gpr a) (.gpr b) (.PostIndex (.gpr n) off) =>
    if n = 31#5 ∨ a = 31#5 ∨ b = 31#5 then none else
      some (({ σ with m := .w64 (.w64 σ.m (σ.x n) (σ.x a)) (.add (σ.x n) 8#64) (σ.x b) }).setX n
        (.add (σ.x n) off))
  | .str .W32 (.gpr t) (.Offset (.gpr n) off) =>
    if n = 31#5 ∨ t = 31#5 then none else some { σ with m := .w32 σ.m (.add (σ.x n) off) (σ.x t) }
  | .simdLdSt1Multi true true _ 1 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else some ((σ.setX n (.add (σ.x n) 16#64)).setV t (.q σ.m (σ.x n)))
  | .simdLdSt1Multi true true _ 2 (.gpr n) true 31#5 t =>
    if n = 31#5 then none else
      some (((σ.setX n (.add (σ.x n) 32#64)).setV t (.q σ.m (σ.x n))).setV (t + 1#5)
        (.q σ.m (.add (σ.x n) 16#64)))
  | _ => none

/-- One instruction; `none` on a shape that is not supported. -/
def sstep (i : Instr) (σ : SSt) : Option SSt :=
  match sstepA i σ with | some r => some r | none => sstepB i σ

def run : List Instr → SSt → Option SSt
  | [], σ => some σ
  | i :: is, σ => (sstep i σ).bind (run is)

structure Agree (s0 s : State) (σ : SSt) : Prop where
  v : ∀ j, s.vregs.regs j = (σ.v j).den s0
  x : ∀ n, s.regs.regs n = (σ.x n).den s0
  m : s.mem = σ.m.den s0
  f : s.pstate = flagsDen s0 σ.f
  sp : s.sp = s0.sp

end T
end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128C1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128C1`
(function offsets 0x89c to 0x8e8 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128C1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128C1 T.init).getD T.init

end AesGcmPlain.D128C1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128C2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128C2`, function
offsets 0x854 to 0x89c of `aes_gcm_dec_128_kernel` (text offset 20228). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128C2 : List (BitVec 32) := [1310722212#32, 1289711621#32, 1848122500#32, 1847729312#32, 2827033670#32, 1578632342#32, 250536085#32, 1324277908#32, 1309162502#32, 1310211079#32, 774119126#32, 251716616#32, 250733270#32, 3389849798#32, 1848974699#32, 1848909097#32, 1849040202#32, 3389915367#32]
def iD128C2 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x16#5 0x16#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128C2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128C2`
(function offsets 0x854 to 0x89c of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128C2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128C2 T.init).getD T.init

end AesGcmPlain.D128C2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128C3Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128C3`, function
offsets 0x814 to 0x854 of `aes_gcm_dec_128_kernel` (text offset 20164). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128C3 : List (BitVec 32) := [1310722212#32, 1289711621#32, 1848122500#32, 1578632746#32, 2827033670#32, 1847663776#32, 1578632342#32, 1310211079#32, 250601611#32, 1309162502#32, 1324343433#32, 774119126#32, 251716616#32, 3389915367#32, 250274506#32, 3389849798#32]
def iD128C3 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x16#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128C3Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128C3`
(function offsets 0x814 to 0x854 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128C3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128C3 T.init).getD T.init

end AesGcmPlain.D128C3Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128F1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128F1`, function
offsets 0x8e8 to 0x960 of `aes_gcm_dec_128_kernel` (text offset 20376). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128F1 : List (BitVec 32) := [2856256494#32, 2453674017#32, 2856256493#32, 3506569249#32, 3405841377#32, 2453674017#32, 2596349390#32, 4043374655#32, 2594157002#32, 2593042857#32, 2657550624#32, 1310203200#32, 1310727333#32, 1310722212#32, 1848122500#32, 2839548996#32, 2315911399#32, 1324146836#32, 1578632328#32, 774118664#32, 1848909097#32, 250667272#32, 250405013#32, 2317942916#32, 2315845830#32, 1522534793#32, 1848122698#32, 252109896#32, 1848974699#32, 2318008485#32]
def iD128F1 : List Instr :=
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0a#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x04#5 0x15#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.BIC) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.BIC) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128F1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128F1`
(function offsets 0x8e8 to 0x960 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128F1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128F1 T.init).getD T.init

end AesGcmPlain.D128F1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128F2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128F2`, function
offsets 0x964 to 0x9ac of `aes_gcm_dec_128_kernel` (text offset 20500). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128F2 : List (BitVec 32) := [1848188286#32, 250143039#32, 1849564490#32, 2852389062#32, 3103788553#32, 2852454631#32, 2835356742#32, 1846100265#32, 1849630026#32, 1848188234#32, 250143048#32, 1846165834#32, 1848122731#32, 1848253803#32, 1846231403#32, 1310722411#32, 2853110752#32, 1275097195#32]
def iD128F2 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x1e#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x000000000000000c#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128F2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128F2`
(function offsets 0x964 to 0x9ac of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128F2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128F2 T.init).getD T.init

end AesGcmPlain.D128F2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128FBChain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128FB`, function
offsets 0x240 to 0x2c0 of `aes_gcm_dec_128_kernel` (text offset 18672). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128FB : List (BitVec 32) := [1289723908#32, 1847663777#32, 1289711622#32, 1847598208#32, 1310722180#32, 1522534793#32, 2852749673#32, 285214092#32, 1289711623#32, 1310722213#32, 1309162547#32, 1310211124#32, 1309162502#32, 3942973471#32, 1310211079#32, 2657550656#32, 2662269216#32, 1522534793#32, 3389850227#32, 2657550657#32, 285214092#32, 2852749673#32, 2662269217#32, 1522534793#32, 285214092#32, 2852749673#32, 3389915796#32, 3389849798#32, 1847729346#32, 3389915367#32, 2827033670#32, 2827046995#32]
def iD128FB : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x06#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x01#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x01#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x00#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x06#5 0x02#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128FBRegs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128FB`
(function offsets 0x240 to 0x2c0 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128FBSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128FB T.init).getD T.init

end AesGcmPlain.D128FBSeg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128HeadChain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128Head`, function
offsets 0x2c to 0x23c of `aes_gcm_dec_128_kernel` (text offset 18140). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128Head : List (BitVec 32) := [3544448037#32, 2852455407#32, 2839555594#32, 2840213773#32, 3506439333#32, 1289713938#32, 2457527461#32, 1279291904#32, 1035997293#32, 1846362541#32, 3546348908#32, 2657550658#32, 1289713939#32, 705364331#32, 1522534796#32, 2657550657#32, 285214092#32, 1311263296#32, 1311270912#32, 1522534793#32, 2852749673#32, 1289713940#32, 285214092#32, 2662269217#32, 1522534793#32, 285214092#32, 1311263328#32, 1311270912#32, 2852749673#32, 2662269218#32, 1522534793#32, 2657550659#32, 2852749673#32, 285214092#32, 2662269219#32, 2336295940#32, 1311263297#32, 1311270945#32, 1289713941#32, 1311263360#32, 1311270912#32, 1289713942#32, 1311263298#32, 1311270978#32, 1289713943#32, 1311263329#32, 1311270945#32, 1289713944#32, 1311263299#32, 1311271011#32, 1311263330#32, 1311270978#32, 1311263361#32, 1311270945#32, 1311263331#32, 1311271011#32, 1279291499#32, 1846231403#32, 1310722411#32, 1311263392#32, 1311270912#32, 1289713945#32, 1311263393#32, 1311270945#32, 1311263363#32, 1311271011#32, 1311263362#32, 1311270978#32, 1289713946#32, 1311263425#32, 1311270945#32, 1311263395#32, 1311271011#32, 1311263394#32, 1311270978#32, 1035998318#32, 1846428110#32, 1311263424#32, 1311270912#32, 1289713947#32, 1311263457#32, 1311270945#32, 1311263426#32, 1311270978#32, 1311263427#32, 1311271011#32, 1311263456#32, 1311270912#32, 1311263458#32, 1311270978#32, 1035995244#32, 1846296972#32, 1311263459#32, 1311271011#32, 1311263488#32, 1311270912#32, 1311263489#32, 1311270945#32, 1311263491#32, 1311271011#32, 1311263490#32, 1311270978#32, 1322068360#32, 1036000367#32, 1846493679#32, 1322084752#32, 2332033189#32, 1311263521#32, 1311270945#32, 1311263522#32, 1311270978#32, 1311263520#32, 1311270912#32, 1848122896#32, 1311263523#32, 1311271011#32, 1311263553#32, 1311270945#32, 1322215889#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263552#32, 1311270912#32, 1322199497#32, 1311263586#32, 1311263587#32, 1311263584#32, 3942973471#32, 1311263585#32, 1848188465#32]
def iD128Head : List Instr :=
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x12#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffffc0#64) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x0d#5 0x8#4 0x0d#5 0x0d#5) ::
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) 32 63) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0d#5 0x2#3 0x0c#5 0x08#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x8#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0d#5 0x6#3 0x0c#5 0x10#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0f#5 0x6#3 0x0e#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0f#5 0x2#3 0x0e#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x11#5 0x11#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128HeadRegs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128Head`
(function offsets 0x2c to 0x23c of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128Head T.init).getD T.init

end AesGcmPlain.D128HeadSeg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128L1`, function
offsets 0x2c4 to 0x458 of `aes_gcm_dec_128_kernel` (text offset 18804). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128L1 : List (BitVec 32) := [1847794915#32, 1846231403#32, 1309162581#32, 1324277948#32, 1310211158#32, 1311263297#32, 1311270945#32, 2657550658#32, 1310722246#32, 2662269218#32, 1522534793#32, 1309162615#32, 1848319108#32, 1578632382#32, 1311263329#32, 1311270945#32, 1310722279#32, 250536125#32, 1310211192#32, 2852749673#32, 250601611#32, 2657550659#32, 774184926#32, 1311263361#32, 1311270945#32, 2662269219#32, 1311263298#32, 1311270978#32, 1578632746#32, 1324343433#32, 1849498987#32, 250405117#32, 1311263393#32, 1311270945#32, 1578632328#32, 1311263299#32, 1311271011#32, 1849433385#32, 1311263296#32, 1311270912#32, 250470620#32, 774118664#32, 1311263331#32, 1311271011#32, 3389850359#32, 250733534#32, 3389915862#32, 1578632415#32, 1311263328#32, 1311270912#32, 1849433451#32, 250274058#32, 1311263363#32, 1311271011#32, 774250495#32, 1311263360#32, 1311270912#32, 1311263425#32, 1311270945#32, 1849564490#32, 1324212424#32, 1311263392#32, 1311270912#32, 1847068671#32, 1324146916#32, 1311263330#32, 1311270978#32, 1578632446#32, 1311263424#32, 1311270912#32, 1848122665#32, 1324409855#32, 3389915928#32, 1311263362#32, 1311270978#32, 774315998#32, 1311263457#32, 1311270945#32, 3389850293#32, 1311263456#32, 1311270912#32, 252109896#32, 1311263394#32, 1311270978#32, 1849498987#32, 1311263489#32, 1311270945#32, 1311263488#32, 1311270912#32, 1849630026#32, 1311263426#32, 1311270978#32, 2827049045#32, 250667998#32, 1847860521#32, 1289711620#32, 1311263521#32, 1311270945#32, 285214092#32, 1311263520#32, 1311270912#32]
def iD128L1 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x07#5 0x03#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x15#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x05#5 0x1c#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x03#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x05#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x05#5 0x1d#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x03#5 0x18#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x07#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x06#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x06#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x08#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x06#5 0x03#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x06#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x07#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x07#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x07#5 0x03#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128L1`
(function offsets 0x2c4 to 0x458 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128L1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128L1 T.init).getD T.init

end AesGcmPlain.D128L1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128L2`, function
offsets 0x45c to 0x57c of `aes_gcm_dec_128_kernel` (text offset 19212). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128L2 : List (BitVec 32) := [1311263458#32, 1311270978#32, 1849564490#32, 1311263553#32, 1311270945#32, 2827051095#32, 1311263552#32, 1311270912#32, 1848188286#32, 1311263395#32, 1311271011#32, 1522534793#32, 250143039#32, 1289711621#32, 1846100265#32, 1311263584#32, 2852749673#32, 1311263427#32, 1311271011#32, 1849564490#32, 1311263585#32, 1311263490#32, 1311270978#32, 1847598208#32, 1311263459#32, 1311271011#32, 1289711622#32, 285214092#32, 1849630026#32, 1847663777#32, 1311263522#32, 1311270978#32, 1289711623#32, 1311263491#32, 1311271011#32, 1310722213#32, 1848188234#32, 1310211079#32, 1311263554#32, 1311270978#32, 1309162502#32, 1311263523#32, 1311271011#32, 2657550656#32, 250143048#32, 2662269216#32, 1522534793#32, 1311263586#32, 2852749673#32, 1846165834#32, 1311263555#32, 1311271011#32, 3389915367#32, 1848122731#32, 1310211124#32, 3389849798#32, 1847729346#32, 1309162547#32, 285214092#32, 1311263587#32, 2657550657#32, 3942973471#32, 1310722180#32, 1848253803#32, 2662269217#32, 1522534793#32, 285214092#32, 3389915796#32, 2827033670#32, 3389850227#32, 2827046995#32, 2852749673#32]
def iD128L2 : List Instr :=
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x1f#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x06#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x01#5 0x14#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x06#5 0x02#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x01#5 0x13#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128L2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128L2`
(function offsets 0x45c to 0x57c of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128L2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128L2 T.init).getD T.init

end AesGcmPlain.D128L2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128LB1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128LB1`, function
offsets 0x580 to 0x6b0 of `aes_gcm_dec_128_kernel` (text offset 19504). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128LB1 : List (BitVec 32) := [1846231403#32, 1309162581#32, 1578632382#32, 1311263296#32, 1311270912#32, 1847794915#32, 1311263297#32, 1311270945#32, 1310211158#32, 1848319108#32, 2657550658#32, 1310722246#32, 1311263328#32, 1311270912#32, 2662269218#32, 1522534793#32, 1309162615#32, 774184926#32, 250601611#32, 1578632746#32, 1310211192#32, 1311263329#32, 1311270945#32, 1578632415#32, 1311263360#32, 1311270912#32, 2852749673#32, 250536125#32, 1578632328#32, 2657550659#32, 1311263298#32, 1311270978#32, 2662269219#32, 250733534#32, 774250495#32, 1310722279#32, 1311263330#32, 1311270978#32, 774118664#32, 1324343433#32, 1311263299#32, 1311271011#32, 1847068671#32, 1324277948#32, 250274058#32, 1849498987#32, 250405117#32, 1324409855#32, 1849433385#32, 1849564490#32, 1324146916#32, 1324212424#32, 1578632446#32, 1311263361#32, 1311270945#32, 1849630026#32, 250470620#32, 1848122665#32, 252109896#32, 1311263331#32, 1311271011#32, 774315998#32, 1849433451#32, 1311263362#32, 1311270978#32, 1847860521#32, 1311263363#32, 1311271011#32, 3389850359#32, 250667998#32, 3389850293#32, 1849498987#32, 1311263394#32, 1311270978#32, 1311263393#32, 1311270945#32]
def iD128LB1 : List Instr :=
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x15#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x05#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x07#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x03#5 0x17#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x05#5 0x03#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x06#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x05#5 0x1d#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x06#5 0x03#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x05#5 0x1c#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x08#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x07#5 0x1d#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x07#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x06#5 0x08#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x07#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x06#5 0x1c#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x07#5 0x03#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128LB1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128LB1`
(function offsets 0x580 to 0x6b0 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128LB1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128LB1 T.init).getD T.init

end AesGcmPlain.D128LB1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128LB2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128LB2`, function
offsets 0x6b4 to 0x7b4 of `aes_gcm_dec_128_kernel` (text offset 19812). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128LB2 : List (BitVec 32) := [1311263392#32, 1311270912#32, 1311263426#32, 1311270978#32, 1849564490#32, 1311263425#32, 1311270945#32, 1311263395#32, 1311271011#32, 1848188286#32, 1311263458#32, 1311270978#32, 1311263457#32, 1311270945#32, 1311263427#32, 1311271011#32, 1311263424#32, 1311270912#32, 1849564490#32, 250143039#32, 1311263489#32, 1311270945#32, 1846100265#32, 1311263459#32, 1311271011#32, 1311263456#32, 1311270912#32, 1849630026#32, 1311263521#32, 1311270945#32, 1311263490#32, 1311270978#32, 1311263488#32, 1311270912#32, 1311263553#32, 1311270945#32, 1848188234#32, 1311263491#32, 1311271011#32, 1311263520#32, 1311270912#32, 1311263585#32, 250143048#32, 3389915928#32, 1311263522#32, 1311270978#32, 1846165834#32, 1311263523#32, 1311271011#32, 1311263552#32, 1311270912#32, 1848122731#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 3389915862#32, 1311263584#32, 2827049045#32, 1311263586#32, 285214092#32, 2827051095#32, 1311263587#32, 1848253803#32]
def iD128LB2 : List Instr :=
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128LB2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128LB2`
(function offsets 0x6b4 to 0x7b4 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128LB2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128LB2 T.init).getD T.init

end AesGcmPlain.D128LB2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T0Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128T0`, function
offsets 0x7b4 to 0x7d8 of `aes_gcm_dec_128_kernel` (text offset 20068). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128T0 : List (BitVec 32) := [3405774981#32, 1289711621#32, 1847598240#32, 1310211079#32, 1309162502#32, 4043358399#32, 3389915367#32, 1846231400#32, 3389849798#32]
def iD128T0 : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x08#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T0Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128T0`
(function offsets 0x7b4 to 0x7d8 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128T0Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128T0 T.init).getD T.init

end AesGcmPlain.D128T0Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128T1`, function
offsets 0x7dc to 0x7f8 of `aes_gcm_dec_128_kernel` (text offset 20108). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128T1 : List (BitVec 32) := [1319246915#32, 1358955916#32, 251716619#32, 251716617#32, 1319181346#32, 251716618#32, 4043342015#32]
def iD128T1 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x0b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x0a#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128T1`
(function offsets 0x7dc to 0x7f8 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128T1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128T1 T.init).getD T.init

end AesGcmPlain.D128T1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128T2`, function
offsets 0x7fc to 0x808 of `aes_gcm_dec_128_kernel` (text offset 20140). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128T2 : List (BitVec 32) := [4043325631#32, 1319181347#32, 1358955916#32]
def iD128T2 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128T2`
(function offsets 0x7fc to 0x808 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128T2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128T2 T.init).getD T.init

end AesGcmPlain.D128T2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T3Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D128T3`, function
offsets 0x80c to 0x810 of `aes_gcm_dec_128_kernel` (text offset 20156). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD128T3 : List (BitVec 32) := [1358955916#32]
def iD128T3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.D128T3Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D128T3`
(function offsets 0x80c to 0x810 of `aes_gcm_dec_128_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D128T3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD128T3 T.init).getD T.init

end AesGcmPlain.D128T3Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.Ghash.Field
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmAllFw
open Polynomial


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

/-- The field element of a block (SP 800-38D bit order: `x_0` is the msb). -/
noncomputable def phi (v : BitVec 128) : (ZMod 2)[X] := polyOf v.getMsbD 128

noncomputable def Pgcm : (ZMod 2)[X] := X ^ 128 + X ^ 7 + X ^ 2 + X + 1

def Rc : BitVec 128 := 0xe1#128 <<< 120

def vstep (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ Rc else v >>> 1

noncomputable abbrev ι := AdjoinRoot.mk Pgcm

/-! ## twist -/


/-! ## injectivity -/


/-! ## The code side -/


def c64 : BitVec 64 := 0xc200000000000000#64


end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllPlainD.Ghash.Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-- The 256-bit value with low product `L`, high product `H` and middle product `M`. -/
def K (L H M : BitVec 128) : BitVec 256 :=
  (hi H ++ (lo H ^^^ hi (M ^^^ L ^^^ H))) ++ ((hi L ^^^ lo (M ^^^ L ^^^ H)) ++ lo L)

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

/-- `GHASH` continued from `Y` over the blocks `cs`. -/
def G (H : BitVec 128) (Y : BitVec 128) (cs : List (BitVec 128)) : BitVec 128 :=
  cs.foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H) Y

end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllPlainD.Kdec.Base.Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The bytes of a 32-bit word in the other order. -/
def bswap32 (w : BitVec 32) : BitVec 32 :=
  w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8

/-- `REV32 .16b`: the bytes of each 32-bit lane reversed. -/
def rev32q (v : BitVec 128) : BitVec 128 :=
  bswap32 (v.extractLsb' 96 32) ++ bswap32 (v.extractLsb' 64 32) ++ bswap32 (v.extractLsb' 32 32) ++
    bswap32 (v.extractLsb' 0 32)

/-- `ADD .4s` with a vector whose only nonzero lane is the top one, holding `i`. -/
def addTop (i : BitVec 32) (w : BitVec 128) : BitVec 128 :=
  (w.extractLsb' 96 32 + i) ++ w.extractLsb' 0 96

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

/-- `Σ c_j • H^(len − j)`: the one-reduction sum of the aggregated GHASH. -/
def aggSum (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => Sp80038D.mul c (hpow H (cs.length + 1)) ^^^ aggSum H cs

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainD.Kdec.Base.Agg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open AesGcmAllFw AesGcmGh Sp80038D

/-- `EXT #8` of a register with itself: the halves swapped. -/
def swap64 (v : BitVec 128) : BitVec 128 := lo v ++ hi v

/-- The reduction of the kernels: two `PMULL`s by `0xc2 << 56`, two `EXT`s, `EOR3`s. -/
def red8 (L H M : BitVec 128) : BitVec 128 :=
  let a : BitVec 128 := M ^^^ L ^^^ H
  let b : BitVec 128 := a ^^^ pm (lo L) c64 ^^^ swap64 L
  H ^^^ pm (lo b) c64 ^^^ swap64 b

/-- The accumulators over a list of blocks, each paired with the table power it is multiplied by:
the head with `H^len`, the last with `H^1`. -/
def accL (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (twist (hpow H (cs.length + 1)))) ^^^ accL H cs
def accH (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (twist (hpow H (cs.length + 1)))) ^^^ accH H cs
def accM (H : BitVec 128) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) ^^^
      accM H cs

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainD.EGen
/-! # Definitions shared by the three plain encrypt kernels

The block a ciphertext register holds (`blkOf`), the hash-key registers `v12 … v17` (`HRegs`, the
same in all three kernels), the AES state before the last round key (`aesPre`), and the inputs
named by register (`rkv`, `pin`, `kx`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec

/-- The block a ciphertext register holds, in GHASH order. -/
def blkOf (v : BitVec 128) : BitVec 128 := swap64 (AesGcmAllFw.rev64 v)

/-- The hash-key registers: `v12 … v15` hold `twist H^1 … twist H^4` with halves swapped, `v16`
and `v17` their Karatsuba halves. -/
structure HRegs (H : BitVec 128) (v : BitVec 5 → BitVec 128) : Prop where
  h1 : v 12#5 = swap64 (twist (hpow H 1))
  h2 : v 13#5 = swap64 (twist (hpow H 2))
  h3 : v 14#5 = swap64 (twist (hpow H 3))
  h4 : v 15#5 = swap64 (twist (hpow H 4))
  m12 : v 16#5 = (lo (twist (hpow H 2)) ^^^ hi (twist (hpow H 2))) ++
    (lo (twist (hpow H 1)) ^^^ hi (twist (hpow H 1)))
  m34 : v 17#5 = (lo (twist (hpow H 4)) ^^^ hi (twist (hpow H 4))) ++
    (lo (twist (hpow H 3)) ^^^ hi (twist (hpow H 3)))

/-- The AES state after `j` full rounds. -/
def wstP (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => rnd (K j) (wstP K p j)
/-- The AES state of `p` with `nr` rounds, before the last round key is added. -/
def aesPre (nr : Nat) (K : Nat → BitVec 128) (p : BitVec 128) : BitVec 128 :=
  aese (K (nr - 1)) (wstP K p (nr - 1))

/-- The round keys `0 … 9` held in `v18 … v27`. -/
def rkv (s : State) (j : Nat) : BitVec 128 := s.vregs.regs (BitVec.ofNat 5 (18 + j))
/-- Input block `i` from `x0`. -/
def pin (s : State) (i : Nat) : BitVec 128 :=
  s.mem.read128 (s.regs.regs 0#5 + BitVec.ofNat 64 (16 * i))
/-- The last round key held in `x13` (low half), `x14` (high half). -/
def kx (s : State) : BitVec 128 := s.regs.regs 14#5 ++ s.regs.regs 13#5

/-- The eight bytes of `d` reversed. -/
def byteRev64 (d : BitVec 64) : BitVec 64 :=
  d.extractLsb' 0 8 ++ d.extractLsb' 8 8 ++ d.extractLsb' 16 8 ++ d.extractLsb' 24 8 ++
    d.extractLsb' 32 8 ++ d.extractLsb' 40 8 ++ d.extractLsb' 48 8 ++ d.extractLsb' 56 8

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.Kdec.Base.Aes
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Fips197

/-- `AESE`'s byte permutation (ShiftRows). -/
def aesePerm (j : Nat) : Nat := [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11].getD j 0

/-- Byte `j` of `AESMC n` (`MixColumns`), in the semantics' XOR order. -/
def mcByte (n : BitVec 128) (j : Nat) : BitVec 8 :=
  let b (k : Nat) : BitVec 8 := n.extractLsb' (8 * (4 * (j / 4) + k)) 8
  match j % 4 with
  | 0 => xtimes (b 0) ^^^ (xtimes (b 1) ^^^ b 1) ^^^ b 2 ^^^ b 3
  | 1 => b 0 ^^^ xtimes (b 1) ^^^ (xtimes (b 2) ^^^ b 2) ^^^ b 3
  | 2 => b 0 ^^^ b 1 ^^^ xtimes (b 2) ^^^ (xtimes (b 3) ^^^ b 3)
  | _ => (xtimes (b 0) ^^^ b 0) ^^^ b 1 ^^^ b 2 ^^^ xtimes (b 3)


/-! ## On byte lists -/

/-- The 16 bytes of a vector register, in memory order. -/
abbrev L16 (v : BitVec 128) : List (BitVec 8) := leBytes 16 v


/-! ## The cipher -/

/-- The register `v2` after `j` full rounds (`AESE` then `AESMC` with round key `K i`). -/
def wst (K : Nat → BitVec 128) (p : BitVec 128) : Nat → BitVec 128
  | 0 => p
  | j + 1 => evalAesOp .AESMC (evalAesOp .AESE (wst K p j) (K j)) (evalAesOp .AESE (wst K p j) (K j))

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainD.PMath
/-! # Mathematics of the plain (`aes-gcm-armv8_64`) kernels, independent of the machine code

The plain kernels build each counter block in general registers: `x10` holds bytes 0–7 of `ivec`,
the low word of `x11` bytes 8–11, and `w12` the byte-reversed 32-bit counter, so the block is
`fmov d, x10; fmov v.d[1], x9` with `x9 = (rev w12) << 32 | w11` (`ctrW`).  The output halves are
XORed with the last round key held in `x13`/`x14` and stored with `stp`.  At the end
`str w9, [x16, #12]` writes the next counter word back to `ivec`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- The counter block of message block `j`, as the plain kernels build it from `c0`, the 16 bytes
of `ivec` read as a register. -/
def ctrW (c0 : BitVec 128) (j : Nat) : BitVec 128 :=
  (AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (c0.extractLsb' 96 32) + BitVec.ofNat 32 j) ++
    c0.extractLsb' 64 32) ++ c0.extractLsb' 0 64

/-! ## The counter written back to `ivec` -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PCtrW
/-! # The plain kernels' counter registers, in the generated terms' shape

The generated segment terms build counter block `j` as
`(zw h ||| (revW c <<< 32)) ++ (l.zeroExtend 128).truncate 64`, where `h = read64 (iv + 8)`,
`l = read64 iv` and `c` is `revW (h >>> 32)` advanced by `addW · 0x001#12` (`subW` in the tail).
`cnt h j` is that counter word after `j` increments; `blk_ctrW` identifies the block with
`ctrW (h ++ l) j` (`PMath`), and `wb_word` gives the word stored by `str w9, [x16, #12]`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmKdec (bswap32)

/-- The counter word (`w12`) after `j` increments. -/
def cnt (h : BitVec 64) (j : Nat) : BitVec 64 :=
  (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j).zeroExtend 64

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.HeadMath
/-! # The head of the dec-128 kernel (`+0x2c … +0x238`) in mathematical form

From the state after the prologue (`x8` the key schedule, `x16` the counter block `ivec`, `x3`
`Xi` followed by the GHASH table): the AES states of the first four counter blocks before the last
round key (`v0 … v3`), the accumulator `Xi` in GHASH order (`v11`), the hash-key registers
(`v12 … v17`), the round keys `0 … 9` (`v18 … v27`) and round key 10 in `x13`/`x14`, the counter
words (`x9`, `x12`) and the end pointers (`x4`, `x5`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- Round key `j` of the schedule at `x8`. -/
def rkm (s : State) (j : Nat) : BitVec 128 :=
  s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * j))
/-- The counter block `ivec` at `x16`. -/
def civ (s : State) : BitVec 128 := s.mem.read128 (s.regs.regs 16#5)
/-- Its high word (bytes 8 … 15). -/
def hiv (s : State) : BitVec 64 := s.mem.read64 (s.regs.regs 16#5 + 8#64)
/-- The 128-bit value at `x3 + o`. -/
def tabv (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

/-! ## Writing -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Call
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

/-! ## Calls -/

/-! ## Hooks -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Port.Base
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

def Reach (cpu : Arm64.V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (Q : State → Prop)
    (s : State) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu (P pl ex) s sf ∧ Q sf

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Port.Steps
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj
open AesGcmAllFw (P lo hi pm revD )

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllPlainD.V2Step
/-! # Stepping the v2 extension word `shl d8, d8, #56` (0x5f785508) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P lo hi)

/-- The extension instruction `shl d8, d8, #56`. -/
def shlI : V2.isa.Instr := .inl (.inl (.shiftImm false 0xf#4 0#3 0xa#5 8#5 8#5))

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllPlainD.Shl
/-! # The one v2 word of the plain kernels, `shl d8, d8, #56`, as a step of a run -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-- The state after `shl d8, d8, #56` at offset `F`. -/
def shlS (s : State) (pc : BitVec 64) : State :=
  { s with pc := pc, vregs := s.vregs.write 8#5 (0#64 ++ (lo (s.vregs.regs 8#5) <<< 56)) }

@[simp] theorem shlS_vregs (s : State) (pc : BitVec 64) (j : BitVec 5) :
    (shlS s pc).vregs.regs j =
      if j = 8#5 then 0#64 ++ (lo (s.vregs.regs 8#5) <<< 56) else s.vregs.regs j := by
  simp only [shlS, VRegFile.write]
@[simp] theorem shlS_regs (s : State) (pc : BitVec 64) : (shlS s pc).regs = s.regs := rfl
@[simp] theorem shlS_mem (s : State) (pc : BitVec 64) : (shlS s pc).mem = s.mem := rfl
@[simp] theorem shlS_sp (s : State) (pc : BitVec 64) : (shlS s pc).sp = s.sp := rfl
@[simp] theorem shlS_pstate (s : State) (pc : BitVec 64) : (shlS s pc).pstate = s.pstate := rfl
@[simp] theorem shlS_status (s : State) (pc : BitVec 64) : (shlS s pc).status = s.status := rfl
@[simp] theorem shlS_pc (s : State) (pc : BitVec 64) : (shlS s pc).pc = pc := rfl

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PEnds
/-! # The ends of the plain kernels: entry branch, prologue, epilogue

All six `aes_gcm_{enc,dec}_*_kernel` functions share
* `+0x0 bti c; +0x4 cbz x1, …` (`reach_entry`);
* the prologue `+0x8 … +0x28` (nine words, `prologue_run`): `stp x19, x20, [sp, #-0x70]!`,
  `mov x16, x4`, `mov x8, x5`, `stp x21, x22 / x23, x24` at `sp + 0x10 / 0x20`, and
  `stp d8 … d15` at `sp + 0x30 … 0x60`;
* the epilogue (eight words, `reach_epilogue`): `ldp x21, x22 / x23, x24`, `ldp d8 … d15`,
  `ldp x19, x20, [sp], #0x70`, `ret`.

The frame is the 112 bytes below the entry `sp`; byte `8 j` of it holds saved register `j`
(`savedVal`: `x19 … x24`, then the low halves of `v8 … v15`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## Stores keep the anonymous bit and never set `lazyFree` -/

structure WOk (m0 m : Memory) : Prop where
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true

/-! ## Bytes -/

/-- Two 64-bit stores at `b + o` and `b + o + 8` (one `stp`). -/
def fpw (m : Memory) (b : BitVec 64) (o : Nat) (x y : BitVec 64) : Memory :=
  (m.write64 (b + BitVec.ofNat 64 o) x).write64 (b + BitVec.ofNat 64 (o + 8)) y


/-! ## Entry -/

/-! ## Prologue -/

def wPro : List (BitVec 32) := [2847495155#32, 2852389872#32, 2852455400#32, 2835438581#32,
  2835506167#32, 1828923368#32, 1828990954#32, 1829058540#32, 1829126126#32]
def iPro : List Instr :=
  (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.PreIndex .sp 0xffffffffffffff90#64)) ::
  (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 4#5) .LSL 0) ::
  (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 5#5) .LSL 0) ::
  (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x10#64)) ::
  (.stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x20#64)) ::
  (.stpSimd .D64 8#5 9#5 (.Offset .sp 0x30#64)) ::
  (.stpSimd .D64 10#5 11#5 (.Offset .sp 0x40#64)) ::
  (.stpSimd .D64 12#5 13#5 (.Offset .sp 0x50#64)) ::
  (.stpSimd .D64 14#5 15#5 (.Offset .sp 0x60#64)) :: []

/-- The value saved at `sp - 112 + 8 j`: `x19 … x24`, then `d8 … d15`. -/
def savedVal (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (j : Nat) : BitVec 64 :=
  if j < 6 then r (BitVec.ofNat 5 (19 + j)) else (v (BitVec.ofNat 5 (2 + j))).truncate 64

/-- The state after the prologue `t`, from the entry state `s` (at `+0x8`) of the kernel at text
offset `K`. -/
structure AtPro (pl : Placement) (ex : String → Option (State → State)) (K : Nat) (s t : State) :
    Prop where
  pc : t.pc = pl.base + BitVec.ofNat 64 (K + 44)
  run : t.status = .Running
  code : (P pl ex).CodeLoaded t.mem
  sp : t.sp = s.sp - 112#64
  al : t.spAligned = true
  regs : t.regs.regs = upd (upd s.regs.regs 16#5 (s.regs.regs 4#5)) 8#5 (s.regs.regs 5#5)
  vregs : t.vregs.regs = s.vregs.regs
  pstate : t.pstate = s.pstate
  /-- only the 112 bytes below `sp` changed -/
  frame : ∀ a, (∀ j, j < 112 → a ≠ s.sp - 112#64 + BitVec.ofNat 64 j) → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  wok : WOk s.mem t.mem
  saved : ∀ j, j < 14 → t.mem.read64 (s.sp - 112#64 + BitVec.ofNat 64 (8 * j)) =
    savedVal s.regs.regs s.vregs.regs j

/-! ## Epilogue -/

def wEpi : List (BitVec 32) := [2839632885#32, 2839700471#32, 1833117672#32, 1833185258#32,
  1833252844#32, 1833320430#32, 2831635443#32]
def iEpi : List Instr :=
  (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x10#64)) ::
  (.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x20#64)) ::
  (.ldpSimd .D64 8#5 9#5 (.Offset .sp 0x30#64)) ::
  (.ldpSimd .D64 10#5 11#5 (.Offset .sp 0x40#64)) ::
  (.ldpSimd .D64 12#5 13#5 (.Offset .sp 0x50#64)) ::
  (.ldpSimd .D64 14#5 15#5 (.Offset .sp 0x60#64)) ::
  (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.PostIndex .sp 0x70#64)) :: []

/-- GPRs after the epilogue that read the frame at `b`. -/
def epiRegs (r : BitVec 5 → BitVec 64) (m : Memory) (b : BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd (upd r 21#5 (m.read64 (b + 0x10#64))) 22#5 (m.read64 (b + 0x10#64 + 8#64)))
    23#5 (m.read64 (b + 0x20#64))) 24#5 (m.read64 (b + 0x20#64 + 8#64)))
    19#5 (m.read64 b)) 20#5 (m.read64 (b + 8#64))

/-- SIMD registers after the epilogue that read the frame at `b`. -/
def epiV (v : BitVec 5 → BitVec 128) (m : Memory) (b : BitVec 64) : BitVec 5 → BitVec 128 :=
  upd (upd (upd (upd (upd (upd (upd (upd v
    8#5 ((m.read64 (b + 0x30#64)).zeroExtend 128)) 9#5 ((m.read64 (b + 0x30#64 + 8#64)).zeroExtend 128))
    10#5 ((m.read64 (b + 0x40#64)).zeroExtend 128)) 11#5 ((m.read64 (b + 0x40#64 + 8#64)).zeroExtend 128))
    12#5 ((m.read64 (b + 0x50#64)).zeroExtend 128)) 13#5 ((m.read64 (b + 0x50#64 + 8#64)).zeroExtend 128))
    14#5 ((m.read64 (b + 0x60#64)).zeroExtend 128)) 15#5 ((m.read64 (b + 0x60#64 + 8#64)).zeroExtend 128)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PBase
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- `n` blocks written one after the other at `a`. -/
def writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) : Nat → Memory
  | 0 => m
  | n + 1 => (writeBlocks m a f n).write128 (a + BitVec.ofNat 64 (16 * n)) (f n)

/-- The round keys `K 0 … K nr` hold the key schedule of `key`. -/
def KeysOkN (nr : Nat) (key : List (BitVec 8)) (K : Nat → BitVec 128) : Prop :=
  ∀ j, j ≤ nr → leBytes 16 (K j) = ((expandedKey key).drop (16 * j)).take 16

/-- The four table entries the plain kernels read (`Xi + 32, 64, 80, 112`). -/
structure TabOk4 (H : BitVec 128) (T : Nat → BitVec 128) : Prop where
  p1 : T 32 = twist (hpow H 1)
  p2 : T 64 = twist (hpow H 2)
  p3 : T 80 = twist (hpow H 3)
  p4 : T 112 = twist (hpow H 4)

/-! ## Stores -/

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PInv
/-! # The run's ghost data and memory invariant, shared by the plain kernels (enc and dec, any key)

`LG`: the ghost of one call (buffers, key, message, `H`, `Xi`, `ivec`, the `ivec` register `c0`,
the registers `r0` and `sp0` the loop keeps). `Layout g m0`: what is known of the memory `m0`
before the run. `MemAt g m0 m k`: `m` differs from `m0` only in the first `k` output blocks, which
hold the output. `LG.acc g enc j`: GHASH over the first `j` ciphertext blocks (the output `y` when
encrypting, the input `x` when decrypting). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

structure LG where
  inp : BitVec 64
  out : BitVec 64
  xiP : BitVec 64
  ivP : BitVec 64
  keyP : BitVec 64
  /-- number of blocks -/
  N : Nat
  key : List (BitVec 8)
  ks : List (BitVec 8)
  x : List (BitVec 8)
  H : BitVec 128
  xi : List (BitVec 8)
  ivb : List (BitVec 8)
  /-- the `ivec` block as a register (`ld1 {v0.16b}, [x16]`) -/
  c0 : BitVec 128
  /-- general registers the run keeps -/
  r0 : BitVec 5 → BitVec 64
  sp0 : BitVec 64

/-- AES rounds of the key. -/
def LG.nr (g : LG) : Nat := rounds g.key.length
/-- The output of the whole call. -/
def LG.y (g : LG) : List (BitVec 8) := gctr g.key (blockOfBytes g.ivb) g.x
/-- The bytes GHASH runs over: the ciphertext. -/
def LG.hx (g : LG) (enc : Bool) : List (BitVec 8) := if enc then g.y else g.x
/-- GHASH after the first `j` ciphertext blocks. -/
def LG.acc (g : LG) (enc : Bool) (j : Nat) : BitVec 128 :=
  G g.H (blockOfBytes g.xi) ((chunks16 ((g.hx enc).take (16 * j))).map blockOfBytes)

/-- Byte `i` from `a` is not an output byte. -/
def LG.Disj (g : LG) (a : BitVec 64) (i : Nat) : Prop :=
  ∀ j, j < 16 * g.N → a + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j

structure Layout (g : LG) (m0 : Memory) : Prop where
  sched : KeySchedOk g.key g.ks
  xLen : g.x.length = 16 * g.N
  bound : 16 * g.N ≤ 2 ^ 36
  /-- the input does not cross `2^63` (the code compares pointers signed) -/
  hsigned : g.inp.toInt + 16 * g.N ≤ 2 ^ 63
  inR : Readable m0 g.inp g.x
  outW : Wr m0 g.out (16 * g.N)
  outR : ∀ j, j < 16 * g.N → (m0.perm (g.out + BitVec.ofNat 64 j)).r = true
  /-- in place or separate buffers -/
  sep : ∀ i j, i < 16 * g.N → j < 16 * g.N →
    g.inp + BitVec.ofNat 64 i = g.out + BitVec.ofNat 64 j → i = j
  keyR : Rd m0 g.keyP (16 * (g.nr + 1))
  keys : KeysOkN g.nr g.key (fun j => m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)))
  keyD : ∀ i, i < 16 * (g.nr + 1) → g.Disj g.keyP i
  /-- `Xi` and the table (`Xi + 32 … Xi + 128`) -/
  xiR : Rd m0 g.xiP 16
  /-- the table only: the context bytes `Xi + 16 … Xi + 31` (`H`) are never read -/
  tabR : Rd m0 (g.xiP + 32#64) 96
  tab : TabOk4 g.H (fun o => m0.read128 (g.xiP + BitVec.ofNat 64 o))
  tabD : ∀ i, i < 128 → (i < 16 ∨ 32 ≤ i) → g.Disj g.xiP i
  xi : Readable m0 g.xiP g.xi
  xiL : g.xi.length = 16
  xiW : Wr m0 g.xiP 16
  ivR : Rd m0 g.ivP 16
  ivW : Wr m0 g.ivP 16
  ivD : ∀ i, i < 16 → g.Disj g.ivP i
  xiv : ∀ i j, i < 16 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ g.ivP + BitVec.ofNat 64 j
  c0 : g.c0 = m0.read128 g.ivP
  c0_iv : leBytes 16 g.c0 = g.ivb

/-- Memory after the first `k` output blocks have been written. -/
structure MemAt (g : LG) (m0 m : Memory) (k : Nat) : Prop where
  frame : ∀ a, (∀ j, j < 16 * k → a ≠ g.out + BitVec.ofNat 64 j) → m.cells a = m0.cells a
  mono : Mono m0 m
  perm : ∀ a, m.perm a = m0.perm a
  written : Readable m g.out (g.y.take (16 * k))
  /-- stores only: `isAnon` kept, `lazyFree` never set -/
  wok : WOk m0 m

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Step
/-! # One iteration of the dec-128 loop (`+0x2c4 … +0x57c`) in closed form

`R s pc = runI iD128L2 (shlS (runI iD128L1 s) pc)`. With `Pb s i` the input block `i` from `x0`
(read before any store of the iteration reaches it: `hd`), the iteration
* loads four input blocks, keeping the last two raw in `v6`, `v7` and the first two byte-reversed
  in `v4`, `v5` (hashed by the next iteration, `loop_ghash`);
* stores four output blocks at `x2` (`R_mem`): the two pending blocks (`v2 ⊕ K10`,
  `v7 ⊕ v3 ⊕ K10`) and the two counter blocks `v0`, `v1` finished on `P 0`, `P 1`;
* starts the counter blocks of the next iteration. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The state after one iteration (before the back branch). -/
def R (s : State) (pc : BitVec 64) : State := runI iD128L2 (shlS (runI iD128L1 s) pc)

/-- The counter block a pair `hi : lo` of general registers makes. -/
def cblk (h l : BitVec 64) : BitVec 128 := h ++ (l.zeroExtend 128).truncate 64

/-- Input block `i` from `x0`. -/
abbrev Pb (s : State) (i : Nat) : BitVec 128 := pin s i

/-- The reads of the iteration see the memory before its stores. -/
abbrev Hd (s : State) : Prop :=
  ∀ t, t < 64 → ∀ u, u < 32 → s.regs.regs 0#5 + BitVec.ofNat 64 t ≠ s.regs.regs 2#5 + BitVec.ofNat 64 u

section
variable (s : State) (pc : BitVec 64)

/-- The general registers the loop keeps. -/
def keptR : List Nat := [1, 3, 4, 5, 8, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31]

end

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.LBMath
/-! # The last batch of the dec-128 kernel (`+0x580 … +0x7b4`, `shl` at `+0x6b0`) in closed form

`RL s pc = runI iD128LB2 (shlS (runI iD128LB1 s) pc)`: the two pending blocks are stored
(`v2 ⊕ K10`, `v7 ⊕ v3 ⊕ K10`), the four held ciphertext blocks hashed into `v11`, and the AES states
of the counter blocks in `v0`, `v1`, `x9`, and `x12` computed before the last round key. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The state after the last batch. -/
def RL (s : State) (pc : BitVec 64) : State := runI iD128LB2 (shlS (runI iD128LB1 s) pc)

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Loop
/-! # The main loop of the dec-128 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (18804 = `+0x2c4`, or 19504 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- Round key `j` in the memory before the run. -/
def Kv (g : LG) (m0 : Memory) (j : Nat) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j))
/-- Input block `j`. -/
def xb (g : LG) (j : Nat) : List (BitVec 8) := (g.x.drop (16 * j)).take 16
/-- Number of four-block batches before the tail. -/
def B4 (g : LG) : Nat := (g.N - 1) / 4

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 off
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (k - 2))
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g)
  r10 : g.r0 10#5 = lo g.c0
  r11 : g.r0 11#5 = zw (hi g.c0)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 10
  x9 : s.regs.regs 9#5 = zw (hi g.c0) ||| (revW (cnt (hi g.c0) (k + 2)) <<< 32)
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 3)
  v0 : s.vregs.regs 0#5 = ctrW g.c0 k
  v1 : s.vregs.regs 1#5 = ctrW g.c0 (k + 1)
  v2 : s.vregs.regs 2#5 = s.vregs.regs 6#5 ^^^ aesPre 10 (Kv g m0) (ctrW g.c0 (k - 2))
  v3 : s.vregs.regs 3#5 = aesPre 10 (Kv g m0) (ctrW g.c0 (k - 1))
  c4 : leBytes 16 (AesGcmAllFw.rev64 (s.vregs.regs 4#5)) = xb g (k - 4)
  c5 : leBytes 16 (AesGcmAllFw.rev64 (s.vregs.regs 5#5)) = xb g (k - 3)
  c6 : leBytes 16 (s.vregs.regs 6#5) = xb g (k - 2)
  c7 : leBytes 16 (s.vregs.regs 7#5) = xb g (k - 1)
  v11 : s.vregs.regs 11#5 = g.acc false (k - 4)
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 10 → rkv s j = Kv g m0 j
  ge4 : 4 ≤ k
  le : k ≤ 4 * B4 g
  mem : MemAt g m0 s.mem (k - 2)

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The block values the iteration stores. -/
def stv (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 2#5 ^^^ kx s
  | 1 => s.vregs.regs 7#5 ^^^ s.vregs.regs 3#5 ^^^ kx s
  | 2 => Pb s 0 ^^^ aesPre 10 (rkv s) (s.vregs.regs 0#5) ^^^ kx s
  | _ => Pb s 1 ^^^ aesPre 10 (rkv s) (s.vregs.regs 1#5) ^^^ kx s

end

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Mid
/-! # The dec-128 kernel from the head's branch (`+0x23c`) to the loop or the last batch

`HdOut`: the state at the head's branch, the AES states of counter blocks `0 … 3` (before the last
round key) in `v0 … v3`, nothing written. `fb_step`: the first batch (`+0x240 … +0x2c0`) when
`B4 ≥ 1`: it loads blocks `0 … 3`, writes blocks `0`, `1` and leaves `At … 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

structure HdOut (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 18668
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp
  x2 : s.regs.regs 2#5 = g.out
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g)
  r10 : g.r0 10#5 = lo g.c0
  r11 : g.r0 11#5 = zw (hi g.c0)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 10
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) 4
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 10 → rkv s j = Kv g m0 j
  aes : ∀ j, j < 4 → s.vregs.regs (BitVec.ofNat 5 j) = aesPre 10 (Kv g m0) (ctrW g.c0 j)
  v11 : s.vregs.regs 11#5 = g.acc false 0
  flags : s.pstate = (AddWithCarry64 g.inp (~~~(g.inp + BitVec.ofNat 64 (64 * B4 g))) true).2
  N1 : 1 ≤ g.N
  mem : MemAt g m0 s.mem 0

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.LB
/-! # The last batch of the dec-128 kernel: from `+0x580` to the tail `+0x7b4`

`TailIn k`: at the tail (text 20068), `k` blocks written and hashed, the AES states of the counter
blocks `k … k+3` (before the last round key) in `v0 … v3`. Reached from the last batch
(`k = 4 B4 ≥ 4`) or straight from the head's branch (`B4 = 0`, `k = 0`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 20068
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 10
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 4)
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 10 → rkv s j = Kv g m0 j
  aes : ∀ j, j < 4 → s.vregs.regs (BitVec.ofNat 5 j) = aesPre 10 (Kv g m0) (ctrW g.c0 (k + j))
  v11 : s.vregs.regs 11#5 = g.acc false k
  kN : k < g.N
  Nk : g.N ≤ k + 4
  mem : MemAt g m0 s.mem k

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.TailAcc
/-! # The GHASH accumulators of the dec-128 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The twisted power `H^p`. -/
def tw (H : BitVec 128) (p : Nat) : BitVec 128 := twist (hpow H p)

def accLp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (tw H (cs.length + 1 + m))) ^^^ accLp H m cs
def accHp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (tw H (cs.length + 1 + m))) ^^^ accHp H m cs
def accMp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c) (lo (tw H (cs.length + 1 + m)) ^^^ hi (tw H (cs.length + 1 + m))) ^^^
      accMp H m cs

/-- The blocks hashed, the first one XORed with the accumulator `Y`. -/
def xorHead (Y : BitVec 128) : List (BitVec 128) → List (BitVec 128)
  | [] => []
  | b :: bs => (Y ^^^ b) :: bs

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.EEnd
/-! # The state of a plain kernel at its epilogue (shared by the encrypt and decrypt kernels)

`AtEnd … E enc R s`: at the epilogue (text offset `E`), `x0 = 16 N`, the general registers from
`x25` on as `R` (the registers after the prologue), only the output, `Xi` and `ivec` bytes changed
from `m0` (the memory after the prologue), the output `y`, `Xi = GHASH` and `ivec` advanced by `N`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D

structure AtEnd (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (E : Nat) (enc : Bool) (R : BitVec 5 → BitVec 64) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 E
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = BitVec.ofNat 64 (16 * g.N)
  hi : ∀ r : BitVec 5, 25 ≤ r.toNat → s.regs.regs r = R r
  /-- only output, `Xi` and `ivec` bytes changed -/
  frame : ∀ a, (∀ j, j < 16 * g.N → a ≠ g.out + BitVec.ofNat 64 j) →
    (∀ j, j < 16 → a ≠ g.xiP + BitVec.ofNat 64 j) → (∀ j, j < 16 → a ≠ g.ivP + BitVec.ofNat 64 j) →
    s.mem.cells a = m0.cells a
  perm : ∀ a, s.mem.perm a = m0.perm a
  wok : WOk m0 s.mem
  out : Readable s.mem g.out g.y
  xi : Readable s.mem g.xiP (bytesOfBlock (g.acc enc g.N))
  iv : Readable s.mem g.ivP (bytesOfBlock (incN g.N (blockOfBytes g.ivb)))

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.Tail
/-! # The tail of the dec-128 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
20164, 20228, 20300, 20376): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- What the entry registers `g.r0` hold (those the tail reads). -/
structure REnvD (g : LG) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r15 : g.r0 15#5 = BitVec.ofNat 64 (16 * g.N)
  r16 : g.r0 16#5 = g.ivP

/-- The general registers the tail keeps until `F1` (`keptR` without `x5`). -/
def keptT : List Nat := [1, 3, 4, 8, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31]

/-- Ciphertext block `i` as a GHASH block. -/
def cb (g : LG) (i : Nat) : BitVec 128 := blockOfBytes (xb g i)

/-- The tail blocks `k … j-1`, the first XORed with the accumulator. -/
def hl (g : LG) (k j : Nat) : List (BitVec 128) :=
  xorHead (g.acc false k) ((List.range (j - k)).map fun i => cb g (k + i))

/-- Text offset of the tail segment with `m` blocks to go. -/
def tcPc : Nat → Nat
  | 4 => 20164
  | 3 => 20228
  | 2 => 20300
  | _ => 20376

structure TC (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k m : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (tcPc m)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (g.N - m + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (g.N - m))
  xk : ∀ r ∈ keptT, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 10
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) g.N
  h : HRegs g.H s.vregs.regs
  ct : leBytes 16 (s.vregs.regs 5#5) = xb g (g.N - m)
  pt : leBytes 16 (s.regs.regs 7#5 ++ s.regs.regs 6#5) = (g.y.drop (16 * (g.N - m))).take 16
  aes : ∀ i, 1 ≤ i → i < m →
    s.vregs.regs (BitVec.ofNat 5 (4 - m + i)) = aesPre 10 (Kv g m0) (ctrW g.c0 (g.N - m + i))
  v8 : s.vregs.regs 8#5 = swap64 (if g.N - m = k then g.acc false k else 0)
  acc : m ≠ 4 → s.vregs.regs 9#5 = accLp g.H m (hl g k (g.N - m)) ∧
    s.vregs.regs 10#5 = accMp g.H m (hl g k (g.N - m)) ∧
    s.vregs.regs 11#5 = accHp g.H m (hl g k (g.N - m))
  kN : k < g.N
  Nk : g.N ≤ k + 4
  m1 : 1 ≤ m
  km : k + m ≤ g.N
  mem : MemAt g m0 s.mem (g.N - m)

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D128.TailFin
/-! # The last block of the dec-128 tail (`F1`, `shl`, `F2`) in closed form

With `x1 = 128 N` the masks are all ones: `F1` leaves `v5`, `x6`, `x7` as they are and the
merge words `x4`, `x5` (read from the output block) are zero, so `F2` stores the pending
plaintext `x7:x6`. `F2` writes the counter word, the output block and `Xi` in this order; the
first two commute (`w128_w32_comm`), giving the order of `end_mem`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D128

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

/-! ## Masks -/

/-- The shift amount of the mask, `(128 - len mod 128) mod 128`. -/
def mAmt (x : BitVec 64) : BitVec 64 :=
  ((0#64) - ((x &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)

/-! ## Memory: the counter word and the output block commute -/

/-! ## `F1` and `F2` -/

end AesGcmPlain.D128
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192C1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192C1`, function
offsets 0x960 to 0x9ac of `aes_gcm_dec_192_kernel` (text offset 25744). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192C1 : List (BitVec 32) := [1310722212#32, 1848122500#32, 1289711621#32, 1578632342#32, 1324212372#32, 1847794848#32, 2827033670#32, 774119126#32, 1848909097#32, 250470549#32, 1310211079#32, 1847068374#32, 1309162502#32, 1324409558#32, 251716616#32, 1848974699#32, 3389915367#32, 3389849798#32, 1849040202#32]
def iD192C1 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x0a#5 0x0a#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192C1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192C1`
(function offsets 0x960 to 0x9ac of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192C1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192C1 T.init).getD T.init

end AesGcmPlain.D192C1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192C2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192C2`, function
offsets 0x918 to 0x960 of `aes_gcm_dec_192_kernel` (text offset 25672). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192C2 : List (BitVec 32) := [1310722212#32, 1289711621#32, 1848122500#32, 251716616#32, 1847729312#32, 1578632342#32, 250536085#32, 2827033670#32, 774119126#32, 1310211079#32, 1848974699#32, 1309162502#32, 1324277908#32, 250733270#32, 1848909097#32, 3389915367#32, 3389849798#32, 1849040202#32]
def iD192C2 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x04#5 0x15#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x0a#5 0x0a#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192C2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192C2`
(function offsets 0x918 to 0x960 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192C2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192C2 T.init).getD T.init

end AesGcmPlain.D192C2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192C3Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192C3`, function
offsets 0x8d8 to 0x918 of `aes_gcm_dec_192_kernel` (text offset 25608). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192C3 : List (BitVec 32) := [1310722212#32, 1289711621#32, 2827033670#32, 1848122500#32, 1847663776#32, 250601611#32, 1309162502#32, 1578632342#32, 1310211079#32, 1578632746#32, 774119126#32, 1324343433#32, 3389849798#32, 251716616#32, 250274506#32, 3389915367#32]
def iD192C3 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x16#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192C3Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192C3`
(function offsets 0x8d8 to 0x918 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192C3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192C3 T.init).getD T.init

end AesGcmPlain.D192C3Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192F1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192F1`, function
offsets 0x9ac to 0xa30 of `aes_gcm_dec_192_kernel` (text offset 25820). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192F1 : List (BitVec 32) := [2856256493#32, 2839548996#32, 2453674017#32, 3506569249#32, 3405841377#32, 2453674017#32, 2856256494#32, 2596349390#32, 4043374655#32, 2593042857#32, 2594157002#32, 2657550624#32, 2315845830#32, 2317942916#32, 2852389062#32, 1310203200#32, 1522534793#32, 1310727333#32, 3103788553#32, 1310722212#32, 1848122500#32, 2318008485#32, 2315911399#32, 1324146836#32, 1578632328#32, 250405013#32, 774118664#32, 1848909097#32, 250667272#32, 1848974699#32, 1848122698#32, 252109896#32, 1848188286#32]
def iD192F1 : List Instr :=
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.BIC) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0a#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x000000000000000c#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.BIC) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x1e#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192F1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192F1`
(function offsets 0x9ac to 0xa30 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192F1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192F1 T.init).getD T.init

end AesGcmPlain.D192F1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192F2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192F2`, function
offsets 0xa34 to 0xa70 of `aes_gcm_dec_192_kernel` (text offset 25956). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192F2 : List (BitVec 32) := [1849564490#32, 250143039#32, 2852454631#32, 2835356742#32, 1846100265#32, 1849630026#32, 1848188234#32, 250143048#32, 1848122731#32, 1846165834#32, 1848253803#32, 1846231403#32, 1310722411#32, 2853110752#32, 1275097195#32]
def iD192F2 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x1f#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192F2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192F2`
(function offsets 0xa34 to 0xa70 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192F2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192F2 T.init).getD T.init

end AesGcmPlain.D192F2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192FBChain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192FB`, function
offsets 0x288 to 0x304 of `aes_gcm_dec_192_kernel` (text offset 23992). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192FB : List (BitVec 32) := [1289723908#32, 1847663777#32, 1847598208#32, 1522534793#32, 1289723910#32, 1309162547#32, 1310211124#32, 1309162502#32, 2852749673#32, 285214092#32, 1310211079#32, 1310722180#32, 2657550656#32, 1310722213#32, 3942973471#32, 3389850227#32, 2662269216#32, 1522534793#32, 2852749673#32, 2657550657#32, 3389915796#32, 285214092#32, 2662269217#32, 3389849798#32, 1522534793#32, 3389915367#32, 2827033670#32, 2852749673#32, 2827046995#32, 285214092#32, 1847729346#32]
def iD192FB : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x01#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x01#5 0x14#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x00#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x06#5 0x02#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192FBRegs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192FB`
(function offsets 0x288 to 0x304 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192FBSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192FB T.init).getD T.init

end AesGcmPlain.D192FBSeg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192HeadChain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192Head`, function
offsets 0x2c to 0x284 of `aes_gcm_dec_192_kernel` (text offset 23388). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192Head : List (BitVec 32) := [2336295940#32, 2839555594#32, 2840344845#32, 1279291904#32, 1289713938#32, 3544448037#32, 2852455407#32, 1289713939#32, 3546348908#32, 705364331#32, 2657550659#32, 1522534796#32, 2657550657#32, 285214092#32, 1289713940#32, 1311263296#32, 1311270912#32, 1522534793#32, 285214092#32, 2852749673#32, 1289713941#32, 2662269217#32, 1522534793#32, 285214092#32, 2657550658#32, 2852749673#32, 2662269218#32, 1522534793#32, 1311263328#32, 1311270912#32, 2852749673#32, 2662269219#32, 1289713942#32, 1311263360#32, 1311270912#32, 1311263298#32, 1311270978#32, 1289713943#32, 1311263297#32, 1311270945#32, 1036000367#32, 1846493679#32, 1311263299#32, 1311271011#32, 1035997293#32, 1846362541#32, 1311263330#32, 1311270978#32, 1035998318#32, 1846428110#32, 1311263329#32, 1311270945#32, 1311263331#32, 1311271011#32, 1035995244#32, 1846296972#32, 1311263362#32, 1311270978#32, 1289713944#32, 1311263392#32, 1311270912#32, 1289713945#32, 1311263361#32, 1311270945#32, 1289713946#32, 1311263363#32, 1311271011#32, 1289713947#32, 1311263394#32, 1311270978#32, 1279291499#32, 1846231403#32, 1310722411#32, 1311263393#32, 1311270945#32, 285214092#32, 1311263395#32, 1311271011#32, 1322199497#32, 1311263424#32, 1311270912#32, 1289713948#32, 1311263425#32, 1311270945#32, 1322215889#32, 1311263426#32, 1311270978#32, 1311263427#32, 1311271011#32, 1322084752#32, 1311263456#32, 1311270912#32, 1289713949#32, 1311263457#32, 1311270945#32, 1311263458#32, 1311270978#32, 1311263459#32, 1311271011#32, 1311263488#32, 1311270912#32, 1311263490#32, 1311270978#32, 1311263491#32, 1311271011#32, 1311263520#32, 1311270912#32, 1311263522#32, 1311270978#32, 1311263523#32, 1311271011#32, 1311263489#32, 1311270945#32, 1311263554#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263521#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263587#32, 1311271011#32, 1311263553#32, 1311270945#32, 3506439333#32, 1311263552#32, 1311270912#32, 2457527461#32, 1311263619#32, 1311271011#32, 2332033189#32, 1311263585#32, 1311270945#32, 3942973471#32, 1311263584#32, 1311270912#32, 1322068360#32, 1311263651#32, 1311263618#32, 1311270978#32, 1311263617#32, 1311270945#32, 1311263616#32, 1311270912#32, 1848122896#32, 1311263650#32, 1311263649#32, 1848188465#32, 1311263648#32]
def iD192Head : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64)) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x12#5) ::
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x13#5) ::
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) 32 63) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x15#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x8#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x0d#5 0x8#4 0x0d#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0f#5 0x2#3 0x0e#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0f#5 0x6#3 0x0e#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0d#5 0x6#3 0x0c#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffffc0#64) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0d#5 0x2#3 0x0c#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1d#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1d#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192HeadRegs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192Head`
(function offsets 0x2c to 0x284 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192Head T.init).getD T.init

end AesGcmPlain.D192HeadSeg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192L1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192L1`, function
offsets 0x308 to 0x4d8 of `aes_gcm_dec_192_kernel` (text offset 24120). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192L1 : List (BitVec 32) := [1311263297#32, 1311270945#32, 1846231403#32, 250536127#32, 1309162581#32, 1310211158#32, 1847794915#32, 1310722279#32, 1311263329#32, 1311270945#32, 2657550658#32, 1311263296#32, 1311270912#32, 1848319108#32, 1324277950#32, 2662269218#32, 1311263361#32, 1311270945#32, 1310211192#32, 1311263328#32, 1311270912#32, 1309162615#32, 1324343433#32, 2657550659#32, 1578632328#32, 250601611#32, 1578632746#32, 1522534793#32, 1311263298#32, 1311270978#32, 2852749673#32, 2662269219#32, 774118664#32, 1578632356#32, 1311263393#32, 1311270945#32, 1311263360#32, 1311270912#32, 3389915862#32, 1311263330#32, 1311270978#32, 774184068#32, 250274058#32, 1311263299#32, 1311271011#32, 1310722246#32, 1311263362#32, 1311270978#32, 250732676#32, 1849630059#32, 3389850293#32, 1311263425#32, 1311270945#32, 1311263392#32, 1311270912#32, 1847860554#32, 1578632415#32, 1311263331#32, 1311271011#32, 1849564457#32, 1311263424#32, 1311270912#32, 1324212446#32, 774250495#32, 250470600#32, 1311263456#32, 1311270912#32, 1849564457#32, 1578632446#32, 1311263457#32, 1311270945#32, 1324146917#32, 1311263363#32, 1311271011#32, 774315998#32, 1311263489#32, 1311270945#32, 1311263488#32, 1311270912#32, 1847068671#32, 1311263395#32, 1311271011#32, 250667998#32, 1848122731#32, 1311263520#32, 1311270912#32, 1324409855#32, 1847926057#32, 1311263521#32, 1311270945#32, 1311263552#32, 1311270912#32, 252109896#32, 250405094#32, 1311263553#32, 1311270945#32, 1849630026#32, 1311263394#32, 1311270978#32, 1311263584#32, 1311270912#32, 1847991659#32, 1311263427#32, 1311271011#32, 1311263426#32, 1311270978#32, 1849564490#32, 1311263616#32, 1311270912#32, 1311263585#32, 1311270945#32, 1848188286#32, 1311263458#32, 1311270978#32, 1311263459#32, 1311271011#32]
def iD192L1 : List Instr :=
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x05#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x15#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x07#5 0x03#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x05#5 0x1e#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x03#5 0x17#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x05#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x08#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x06#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x06#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x06#5 0x03#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x06#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x07#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x07#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x07#5 0x03#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1f#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x07#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192L1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192L1`
(function offsets 0x308 to 0x4d8 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192L1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192L1 T.init).getD T.init

end AesGcmPlain.D192L1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192L2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192L2`, function
offsets 0x4dc to 0x600 of `aes_gcm_dec_192_kernel` (text offset 24588). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192L2 : List (BitVec 32) := [1311263617#32, 1311270945#32, 1311263490#32, 1311270978#32, 1289711620#32, 1311263491#32, 1311271011#32, 1849564490#32, 250143039#32, 1289711621#32, 3389850359#32, 1311263522#32, 1311270978#32, 1846100265#32, 1311263648#32, 285214092#32, 1311263523#32, 1311271011#32, 1849630026#32, 1311263554#32, 1311270978#32, 1289711622#32, 1311263649#32, 1289711623#32, 1522534793#32, 1311263555#32, 1311271011#32, 2827049045#32, 1311263586#32, 1311270978#32, 1848188234#32, 3942973471#32, 1847598208#32, 3389915928#32, 1847663777#32, 1311263618#32, 1311270978#32, 2852749673#32, 1311263587#32, 1311271011#32, 250143048#32, 1309162547#32, 1309162502#32, 2827051095#32, 1310722213#32, 1311263650#32, 1310211079#32, 1311263619#32, 1311271011#32, 1310211124#32, 2657550656#32, 285214092#32, 1846165834#32, 1847729346#32, 2662269216#32, 1522534793#32, 3389849798#32, 2852749673#32, 1848122731#32, 2657550657#32, 285214092#32, 3389850227#32, 2662269217#32, 1522534793#32, 3389915796#32, 3389915367#32, 2827033670#32, 1848253803#32, 285214092#32, 1310722180#32, 2852749673#32, 1311263651#32, 2827046995#32]
def iD192L2 : List Instr :=
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x1f#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1d#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1d#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x07#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x01#5 0x13#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1d#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x01#5 0x14#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x00#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x06#5 0x02#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1d#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192L2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192L2`
(function offsets 0x4dc to 0x600 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192L2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192L2 T.init).getD T.init

end AesGcmPlain.D192L2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192LB1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192LB1`, function
offsets 0x604 to 0x74c of `aes_gcm_dec_192_kernel` (text offset 24884). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192LB1 : List (BitVec 32) := [1310211158#32, 1846231403#32, 1847794915#32, 1311263297#32, 1311270945#32, 1309162581#32, 1311263296#32, 1311270912#32, 1578632746#32, 1848319108#32, 2657550658#32, 1311263329#32, 1311270945#32, 1309162615#32, 1311263328#32, 1311270912#32, 1310211192#32, 250601611#32, 1578632328#32, 2657550659#32, 1311263361#32, 1311270945#32, 1310722246#32, 1324343433#32, 2662269218#32, 1522534793#32, 2852749673#32, 774118664#32, 1578632356#32, 250536127#32, 3389915928#32, 2662269219#32, 1311263360#32, 1311270912#32, 3389850293#32, 1324277950#32, 3389915862#32, 774184068#32, 250274058#32, 3389850359#32, 2827049045#32, 1310722279#32, 2827051095#32, 1311263299#32, 1311271011#32, 1849564457#32, 250732676#32, 285214092#32, 1324212446#32, 1849630059#32, 1311263298#32, 1311270978#32, 1847860554#32, 1578632415#32, 1311263331#32, 1311271011#32, 1311263330#32, 1311270978#32, 1849564457#32, 774250495#32, 250470600#32, 1311263362#32, 1311270978#32, 1578632446#32, 1311263363#32, 1311271011#32, 1847068671#32, 250405094#32, 1311263392#32, 1311270912#32, 774315998#32, 1311263393#32, 1311270945#32, 1324409855#32, 1848122731#32, 1311263424#32, 1311270912#32, 1324146917#32, 252109896#32, 250667998#32, 1311263394#32, 1311270978#32]
def iD192LB1 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x16#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x07#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x03#5 0x18#5) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x05#5 0x1f#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x05#5 0x1e#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x08#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x04#5 0x04#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x06#5 0x1e#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x06#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x06#5 0x03#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x06#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x07#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x07#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x07#5 0x03#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x1f#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x07#5 0x05#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x1e#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192LB1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192LB1`
(function offsets 0x604 to 0x74c of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192LB1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192LB1 T.init).getD T.init

end AesGcmPlain.D192LB1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192LB2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192LB2`, function
offsets 0x750 to 0x878 of `aes_gcm_dec_192_kernel` (text offset 25216). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192LB2 : List (BitVec 32) := [1847926057#32, 1311263456#32, 1311270912#32, 1849630026#32, 1311263426#32, 1311270978#32, 250143039#32, 1847991659#32, 1311263488#32, 1311270912#32, 1311263395#32, 1311271011#32, 1849564490#32, 1311263458#32, 1311270978#32, 1311263520#32, 1311270912#32, 1848188286#32, 1311263427#32, 1311271011#32, 1311263490#32, 1311270978#32, 1846100265#32, 1311263552#32, 1311270912#32, 1311263459#32, 1311271011#32, 1849564490#32, 1311263425#32, 1311270945#32, 1311263522#32, 1311270978#32, 1311263584#32, 1311270912#32, 1311263457#32, 1311270945#32, 1311263491#32, 1311271011#32, 1849630026#32, 1311263616#32, 1311270912#32, 1311263489#32, 1311270945#32, 1311263523#32, 1311271011#32, 1311263554#32, 1311270978#32, 1848188234#32, 1311263521#32, 1311270945#32, 1311263555#32, 1311271011#32, 1311263586#32, 1311270978#32, 1311263553#32, 1311270945#32, 1311263587#32, 1311271011#32, 250143048#32, 1311263585#32, 1311270945#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1846165834#32, 1311263617#32, 1311270945#32, 1311263648#32, 1848122731#32, 1311263650#32, 1311263649#32, 1311263651#32, 1848253803#32]
def iD192LB2 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x1f#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1d#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1d#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192LB2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192LB2`
(function offsets 0x750 to 0x878 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192LB2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192LB2 T.init).getD T.init

end AesGcmPlain.D192LB2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T0Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192T0`, function
offsets 0x878 to 0x89c of `aes_gcm_dec_192_kernel` (text offset 25512). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192T0 : List (BitVec 32) := [3405774981#32, 1289711621#32, 1847598240#32, 1310211079#32, 1309162502#32, 1846231400#32, 4043358399#32, 3389915367#32, 3389849798#32]
def iD192T0 : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x08#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T0Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192T0`
(function offsets 0x878 to 0x89c of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192T0Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192T0 T.init).getD T.init

end AesGcmPlain.D192T0Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192T1`, function
offsets 0x8a0 to 0x8bc of `aes_gcm_dec_192_kernel` (text offset 25552). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192T1 : List (BitVec 32) := [251716619#32, 251716617#32, 1319246915#32, 1319181346#32, 1358955916#32, 251716618#32, 4043342015#32]
def iD192T1 : List Instr :=
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x0b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x0a#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192T1`
(function offsets 0x8a0 to 0x8bc of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192T1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192T1 T.init).getD T.init

end AesGcmPlain.D192T1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192T2`, function
offsets 0x8c0 to 0x8cc of `aes_gcm_dec_192_kernel` (text offset 25584). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192T2 : List (BitVec 32) := [1319181347#32, 4043325631#32, 1358955916#32]
def iD192T2 : List Instr :=
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192T2`
(function offsets 0x8c0 to 0x8cc of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192T2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192T2 T.init).getD T.init

end AesGcmPlain.D192T2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T3Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D192T3`, function
offsets 0x8d0 to 0x8d4 of `aes_gcm_dec_192_kernel` (text offset 25600). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD192T3 : List (BitVec 32) := [1358955916#32]
def iD192T3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.D192T3Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D192T3`
(function offsets 0x8d0 to 0x8d4 of `aes_gcm_dec_192_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D192T3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD192T3 T.init).getD T.init

end AesGcmPlain.D192T3Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.HeadMath
/-! # The head of the dec-192 kernel (`+0x2c … +0x238`) in mathematical form

From the state after the prologue (`x8` the key schedule, `x16` the counter block `ivec`, `x3`
`Xi` followed by the GHASH table): the AES states of the first four counter blocks before the last
round key (`v0 … v3`), the accumulator `Xi` in GHASH order (`v11`), the hash-key registers
(`v12 … v17`), the round keys `0 … 9` (`v18 … v27`) and round key 10 in `x13`/`x14`, the counter
words (`x9`, `x12`) and the end pointers (`x4`, `x5`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- Round key `j` of the schedule at `x8`. -/
def rkm (s : State) (j : Nat) : BitVec 128 :=
  s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * j))
/-- The counter block `ivec` at `x16`. -/
def civ (s : State) : BitVec 128 := s.mem.read128 (s.regs.regs 16#5)
/-- Its high word (bytes 8 … 15). -/
def hiv (s : State) : BitVec 64 := s.mem.read64 (s.regs.regs 16#5 + 8#64)
/-- The 128-bit value at `x3 + o`. -/
def tabv (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Step
/-! # One iteration of the dec-192 loop (`+0x2c4 … +0x57c`) in closed form

`R s pc = runI iD192L2 (shlS (runI iD192L1 s) pc)`. With `Pb s i` the input block `i` from `x0`
(read before any store of the iteration reaches it: `hd`), the iteration
* loads four input blocks, keeping the last two raw in `v6`, `v7` and the first two byte-reversed
  in `v4`, `v5` (hashed by the next iteration, `loop_ghash`);
* stores four output blocks at `x2` (`R_mem`): the two pending blocks (`v2 ⊕ K10`,
  `v7 ⊕ v3 ⊕ K10`) and the two counter blocks `v0`, `v1` finished on `P 0`, `P 1`;
* starts the counter blocks of the next iteration. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The state after one iteration (before the back branch). -/
def R (s : State) (pc : BitVec 64) : State := runI iD192L2 (shlS (runI iD192L1 s) pc)

/-- The counter block a pair `hi : lo` of general registers makes. -/
def cblk (h l : BitVec 64) : BitVec 128 := h ++ (l.zeroExtend 128).truncate 64

/-- Input block `i` from `x0`. -/
abbrev Pb (s : State) (i : Nat) : BitVec 128 := pin s i

section
variable (s : State) (pc : BitVec 64)

/-- The general registers the loop keeps. -/
def keptR : List Nat := [1, 3, 4, 5, 8, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31]

end

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.LBMath
/-! # The last batch of the dec-192 kernel (`+0x580 … +0x7b4`, `shl` at `+0x6b0`) in closed form

`RL s pc = runI iD192LB2 (shlS (runI iD192LB1 s) pc)`: the two pending blocks are stored
(`v2 ⊕ K10`, `v7 ⊕ v3 ⊕ K10`), the four held ciphertext blocks hashed into `v11`, and the AES states
of the counter blocks in `v0`, `v1`, `x9`, and `x12` computed before the last round key. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The state after the last batch. -/
def RL (s : State) (pc : BitVec 64) : State := runI iD192LB2 (shlS (runI iD192LB1 s) pc)

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Loop
/-! # The main loop of the dec-192 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (24120 = `+0x2c4`, or 24884 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- Round key `j` in the memory before the run. -/
def Kv (g : LG) (m0 : Memory) (j : Nat) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j))
/-- Input block `j`. -/
def xb (g : LG) (j : Nat) : List (BitVec 8) := (g.x.drop (16 * j)).take 16
/-- Number of four-block batches before the tail. -/
def B4 (g : LG) : Nat := (g.N - 1) / 4

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 off
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (k - 2))
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g)
  r10 : g.r0 10#5 = lo g.c0
  r11 : g.r0 11#5 = zw (hi g.c0)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 12
  x9 : s.regs.regs 9#5 = zw (hi g.c0) ||| (revW (cnt (hi g.c0) (k + 2)) <<< 32)
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 3)
  v0 : s.vregs.regs 0#5 = ctrW g.c0 k
  v1 : s.vregs.regs 1#5 = ctrW g.c0 (k + 1)
  v2 : s.vregs.regs 2#5 = s.vregs.regs 6#5 ^^^ aesPre 12 (Kv g m0) (ctrW g.c0 (k - 2))
  v3 : s.vregs.regs 3#5 = aesPre 12 (Kv g m0) (ctrW g.c0 (k - 1))
  c4 : leBytes 16 (AesGcmAllFw.rev64 (s.vregs.regs 4#5)) = xb g (k - 4)
  c5 : leBytes 16 (AesGcmAllFw.rev64 (s.vregs.regs 5#5)) = xb g (k - 3)
  c6 : leBytes 16 (s.vregs.regs 6#5) = xb g (k - 2)
  c7 : leBytes 16 (s.vregs.regs 7#5) = xb g (k - 1)
  v11 : s.vregs.regs 11#5 = g.acc false (k - 4)
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 12 → rkv s j = Kv g m0 j
  ge4 : 4 ≤ k
  le : k ≤ 4 * B4 g
  mem : MemAt g m0 s.mem (k - 2)

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The block values the iteration stores. -/
def stv (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 2#5 ^^^ kx s
  | 1 => s.vregs.regs 7#5 ^^^ s.vregs.regs 3#5 ^^^ kx s
  | 2 => Pb s 0 ^^^ aesPre 12 (rkv s) (s.vregs.regs 0#5) ^^^ kx s
  | _ => Pb s 1 ^^^ aesPre 12 (rkv s) (s.vregs.regs 1#5) ^^^ kx s

end

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Mid
/-! # The dec-192 kernel from the head's branch (`+0x23c`) to the loop or the last batch

`HdOut`: the state at the head's branch, the AES states of counter blocks `0 … 3` (before the last
round key) in `v0 … v3`, nothing written. `fb_step`: the first batch (`+0x240 … +0x2c0`) when
`B4 ≥ 1`: it loads blocks `0 … 3`, writes blocks `0`, `1` and leaves `At … 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

structure HdOut (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 23988
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp
  x2 : s.regs.regs 2#5 = g.out
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g)
  r10 : g.r0 10#5 = lo g.c0
  r11 : g.r0 11#5 = zw (hi g.c0)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 12
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) 4
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 12 → rkv s j = Kv g m0 j
  aes : ∀ j, j < 4 → s.vregs.regs (BitVec.ofNat 5 j) = aesPre 12 (Kv g m0) (ctrW g.c0 j)
  v11 : s.vregs.regs 11#5 = g.acc false 0
  flags : s.pstate = (AddWithCarry64 g.inp (~~~(g.inp + BitVec.ofNat 64 (64 * B4 g))) true).2
  N1 : 1 ≤ g.N
  mem : MemAt g m0 s.mem 0

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.LB
/-! # The last batch of the dec-192 kernel: from `+0x580` to the tail `+0x7b4`

`TailIn k`: at the tail (text 25512), `k` blocks written and hashed, the AES states of the counter
blocks `k … k+3` (before the last round key) in `v0 … v3`. Reached from the last batch
(`k = 4 B4 ≥ 4`) or straight from the head's branch (`B4 = 0`, `k = 0`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 25512
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 12
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 4)
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 12 → rkv s j = Kv g m0 j
  aes : ∀ j, j < 4 → s.vregs.regs (BitVec.ofNat 5 j) = aesPre 12 (Kv g m0) (ctrW g.c0 (k + j))
  v11 : s.vregs.regs 11#5 = g.acc false k
  kN : k < g.N
  Nk : g.N ≤ k + 4
  mem : MemAt g m0 s.mem k

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.TailAcc
/-! # The GHASH accumulators of the dec-192 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The twisted power `H^p`. -/
def tw (H : BitVec 128) (p : Nat) : BitVec 128 := twist (hpow H p)

def accLp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (tw H (cs.length + 1 + m))) ^^^ accLp H m cs
def accHp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (tw H (cs.length + 1 + m))) ^^^ accHp H m cs
def accMp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c) (lo (tw H (cs.length + 1 + m)) ^^^ hi (tw H (cs.length + 1 + m))) ^^^
      accMp H m cs

/-- The blocks hashed, the first one XORed with the accumulator `Y`. -/
def xorHead (Y : BitVec 128) : List (BitVec 128) → List (BitVec 128)
  | [] => []
  | b :: bs => (Y ^^^ b) :: bs

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Tail
/-! # The tail of the dec-192 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
25608, 25672, 25744, 25820): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- What the entry registers `g.r0` hold (those the tail reads). -/
structure REnvD (g : LG) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r15 : g.r0 15#5 = BitVec.ofNat 64 (16 * g.N)
  r16 : g.r0 16#5 = g.ivP

/-- The general registers the tail keeps until `F1` (`keptR` without `x5`). -/
def keptT : List Nat := [1, 3, 4, 8, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31]

/-- Ciphertext block `i` as a GHASH block. -/
def cb (g : LG) (i : Nat) : BitVec 128 := blockOfBytes (xb g i)

/-- The tail blocks `k … j-1`, the first XORed with the accumulator. -/
def hl (g : LG) (k j : Nat) : List (BitVec 128) :=
  xorHead (g.acc false k) ((List.range (j - k)).map fun i => cb g (k + i))

/-- Text offset of the tail segment with `m` blocks to go. -/
def tcPc : Nat → Nat
  | 4 => 25608
  | 3 => 25672
  | 2 => 25744
  | _ => 25820

structure TC (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k m : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (tcPc m)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (g.N - m + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (g.N - m))
  xk : ∀ r ∈ keptT, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 12
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) g.N
  h : HRegs g.H s.vregs.regs
  ct : leBytes 16 (s.vregs.regs 5#5) = xb g (g.N - m)
  pt : leBytes 16 (s.regs.regs 7#5 ++ s.regs.regs 6#5) = (g.y.drop (16 * (g.N - m))).take 16
  aes : ∀ i, 1 ≤ i → i < m →
    s.vregs.regs (BitVec.ofNat 5 (4 - m + i)) = aesPre 12 (Kv g m0) (ctrW g.c0 (g.N - m + i))
  v8 : s.vregs.regs 8#5 = swap64 (if g.N - m = k then g.acc false k else 0)
  acc : m ≠ 4 → s.vregs.regs 9#5 = accLp g.H m (hl g k (g.N - m)) ∧
    s.vregs.regs 10#5 = accMp g.H m (hl g k (g.N - m)) ∧
    s.vregs.regs 11#5 = accHp g.H m (hl g k (g.N - m))
  kN : k < g.N
  Nk : g.N ≤ k + 4
  m1 : 1 ≤ m
  km : k + m ≤ g.N
  mem : MemAt g m0 s.mem (g.N - m)

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.TailFin
/-! # The last block of the dec-192 tail (`F1`, `shl`, `F2`) in closed form

With `x1 = 128 N` the masks are all ones: `F1` leaves `v5`, `x6`, `x7` as they are and the
merge words `x4`, `x5` (read from the output block) are zero, so `F2` stores the pending
plaintext `x7:x6`. `F1` writes the counter word, `F2` the output block and `Xi`; the
first two commute (`w128_w32_comm`), giving the order of `end_mem`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

/-! ## Masks -/

/-- The shift amount of the mask, `(128 - len mod 128) mod 128`. -/
def mAmt (x : BitVec 64) : BitVec 64 :=
  ((0#64) - ((x &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)

/-! ## Memory: the counter word and the output block commute -/

/-! ## `F1` and `F2` -/

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256C1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256C1`, function
offsets 0xa2c to 0xa78 of `aes_gcm_dec_256_kernel` (text offset 31580). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256C1 : List (BitVec 32) := [2827033670#32, 1310722212#32, 1289711621#32, 1848122500#32, 251716616#32, 1578632342#32, 1847794848#32, 1324212372#32, 774119126#32, 250470549#32, 1309162502#32, 1847068374#32, 1310211079#32, 1324409558#32, 3389849798#32, 1848974699#32, 1848909097#32, 1849040202#32, 3389915367#32]
def iD256C1 : List Instr :=
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x16#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x16#5 0x16#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256C1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256C1`
(function offsets 0xa2c to 0xa78 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256C1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256C1 T.init).getD T.init

end AesGcmPlain.D256C1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256C2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256C2`, function
offsets 0x9e4 to 0xa2c of `aes_gcm_dec_256_kernel` (text offset 31508). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256C2 : List (BitVec 32) := [1310722212#32, 1289711621#32, 1848122500#32, 2827033670#32, 1847729312#32, 1578632342#32, 250536085#32, 1324277908#32, 774119126#32, 1309162502#32, 1310211079#32, 1848974699#32, 251716616#32, 250733270#32, 1848909097#32, 3389849798#32, 1849040202#32, 3389915367#32]
def iD256C2 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x16#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256C2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256C2`
(function offsets 0x9e4 to 0xa2c of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256C2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256C2 T.init).getD T.init

end AesGcmPlain.D256C2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256C3Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256C3`, function
offsets 0x9a4 to 0x9e4 of `aes_gcm_dec_256_kernel` (text offset 31444). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256C3 : List (BitVec 32) := [1310722212#32, 1289711621#32, 2827033670#32, 1578632746#32, 1848122500#32, 1847663776#32, 1578632342#32, 1309162502#32, 1310211079#32, 774119126#32, 251716616#32, 1324343433#32, 250274506#32, 3389849798#32, 250601611#32, 3389915367#32]
def iD256C3 : List Instr :=
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x16#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x16#5 0x16#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x16#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256C3Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256C3`
(function offsets 0x9a4 to 0x9e4 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256C3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256C3 T.init).getD T.init

end AesGcmPlain.D256C3Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256F1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256F1`, function
offsets 0xa78 to 0xafc of `aes_gcm_dec_256_kernel` (text offset 31656). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256F1 : List (BitVec 32) := [2453674017#32, 2856256494#32, 3506569249#32, 2856256493#32, 2839548996#32, 3405841377#32, 2453674017#32, 2596349390#32, 4043374655#32, 2593042857#32, 2594157002#32, 2657550624#32, 2315845830#32, 1310203200#32, 2317942916#32, 1522534793#32, 2318008485#32, 2852389062#32, 2315911399#32, 2852454631#32, 1310727333#32, 1310722212#32, 1848122500#32, 250405013#32, 1578632328#32, 774118664#32, 1324146836#32, 250667272#32, 1848909097#32, 1848974699#32, 1848122698#32, 252109896#32, 1848188262#32]
def iD256F1 : List Instr :=
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64) ::
  (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x01#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0a#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.BIC) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.BIC) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x04#5 0x15#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x04#5 0x14#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x14#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x06#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256F1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256F1`
(function offsets 0xa78 to 0xafc of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256F1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256F1 T.init).getD T.init

end AesGcmPlain.D256F1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256F2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256F2`, function
offsets 0xb00 to 0xb3c of `aes_gcm_dec_256_kernel` (text offset 31792). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256F2 : List (BitVec 32) := [1847991626#32, 250143015#32, 1846100265#32, 1848057162#32, 1848188234#32, 250143048#32, 1846165834#32, 1848122731#32, 2835356742#32, 3103788553#32, 1848253803#32, 1846231403#32, 1310722411#32, 2853110752#32, 1275097195#32]
def iD256F2 : List Instr :=
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x000000000000000c#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256F2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256F2`
(function offsets 0xb00 to 0xb3c of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256F2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256F2 T.init).getD T.init

end AesGcmPlain.D256F2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256FBChain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256FB`, function
offsets 0x2d0 to 0x350 of `aes_gcm_dec_256_kernel` (text offset 29696). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256FB : List (BitVec 32) := [1289723908#32, 1522534793#32, 1847598208#32, 1847663777#32, 1310722213#32, 1289711622#32, 1310211079#32, 1309162502#32, 1310722180#32, 285214092#32, 2657550656#32, 2852749673#32, 2662269216#32, 1522534793#32, 285214092#32, 1309162547#32, 2852749673#32, 1310211124#32, 3389915367#32, 3389849798#32, 2827033670#32, 2657550657#32, 1289711623#32, 2662269217#32, 1522534793#32, 285214092#32, 3389850227#32, 2852749673#32, 3389915796#32, 2827046995#32, 1847729346#32, 3942973471#32]
def iD256FB : List Instr :=
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 2 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x01#5 0x13#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x01#5 0x14#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x07#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x06#5 0x02#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256FBRegs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256FB`
(function offsets 0x2d0 to 0x350 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256FBSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256FB T.init).getD T.init

end AesGcmPlain.D256FBSeg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256HeadChain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256Head`, function
offsets 0x2c to 0x2cc of `aes_gcm_dec_256_kernel` (text offset 29020). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256Head : List (BitVec 32) := [3544448037#32, 2852455407#32, 2839555594#32, 2840475917#32, 1289713938#32, 3506439333#32, 1289713939#32, 2457527461#32, 2336295940#32, 1289713940#32, 3546348908#32, 1289713941#32, 705364331#32, 1289713942#32, 2332033189#32, 1522534796#32, 285214092#32, 2657550659#32, 1522534793#32, 285214092#32, 2657550657#32, 2852749673#32, 1279291904#32, 2662269217#32, 1522534793#32, 285214092#32, 2657550658#32, 2852749673#32, 2662269218#32, 1522534793#32, 2852749673#32, 1289713943#32, 2662269219#32, 285214092#32, 1289713944#32, 1289713945#32, 1289713946#32, 1311263296#32, 1311270912#32, 1035998318#32, 1846428110#32, 1311263299#32, 1311271011#32, 1036000367#32, 1846493679#32, 1311263297#32, 1311270945#32, 1035997293#32, 1846362541#32, 1311263298#32, 1311270978#32, 1289713947#32, 1311263328#32, 1311270912#32, 1311263329#32, 1311270945#32, 1279291499#32, 1846231403#32, 1310722411#32, 1311263330#32, 1311270978#32, 1289713948#32, 1311263331#32, 1311271011#32, 1289713949#32, 1311263360#32, 1311270912#32, 1035995244#32, 1846296972#32, 1311263362#32, 1311270978#32, 1289713950#32, 1311263363#32, 1311271011#32, 1311263392#32, 1311270912#32, 1311263361#32, 1311270945#32, 1311263395#32, 1311271011#32, 1311263424#32, 1311270912#32, 3942973471#32, 1311263394#32, 1311270978#32, 1311263393#32, 1311270945#32, 1311263427#32, 1311271011#32, 1311263426#32, 1311270978#32, 1311263425#32, 1311270945#32, 1311263459#32, 1311271011#32, 1311263456#32, 1311270912#32, 1311263457#32, 1311270945#32, 1311263458#32, 1311270978#32, 1311263488#32, 1311270912#32, 1311263491#32, 1311271011#32, 1311263489#32, 1311270945#32, 1311263490#32, 1311270978#32, 1311263520#32, 1311270912#32, 1311263521#32, 1311270945#32, 1311263523#32, 1311271011#32, 1311263552#32, 1311270912#32, 1311263522#32, 1311270978#32, 1311263555#32, 1311271011#32, 1311263553#32, 1311270945#32, 1311263584#32, 1311270912#32, 1311263554#32, 1311270978#32, 1289713951#32, 1311263585#32, 1311270945#32, 1311263616#32, 1311270912#32, 1311263587#32, 1311271011#32, 1311263617#32, 1311270945#32, 1311263586#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263648#32, 1311270912#32, 1311263618#32, 1311270978#32, 1311263651#32, 1311271011#32, 1311263649#32, 1311270945#32, 1311263650#32, 1311270978#32, 1322199497#32, 1322215889#32, 1322068360#32, 1322084752#32, 1311263681#32, 1311270945#32, 1311263680#32, 1311270912#32, 1311263682#32, 1311270978#32, 1311263683#32, 1311271011#32, 1848188465#32, 1311263713#32, 1311263714#32, 1848122896#32, 1311263715#32, 1311263712#32]
def iD256Head : List Instr :=
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x01#5) 3 63) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64)) ::
  (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64)) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x12#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x13#5) ::
  (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffffc0#64) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x14#5) ::
  (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) 32 63) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x15#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x16#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x17#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x18#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x19#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) ::
  (Arm64.Instr.simdExt true 0x0e#5 0x8#4 0x0e#5 0x0e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) ::
  (Arm64.Instr.simdExt true 0x0f#5 0x8#4 0x0f#5 0x0f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) ::
  (Arm64.Instr.simdExt true 0x0d#5 0x8#4 0x0d#5 0x0d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x0b#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x0c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) ::
  (Arm64.Instr.simdExt true 0x0c#5 0x8#4 0x0c#5 0x0c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x2#2 1 (Arm64.Reg.gpr 0x08#5) true 0x1f#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0f#5 0x2#3 0x0e#5 0x09#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0f#5 0x6#3 0x0e#5 0x11#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0d#5 0x2#3 0x0c#5 0x08#5) ::
  (Arm64.Instr.simdPermute true 0x3#2 0x0d#5 0x6#3 0x0c#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x11#5 0x11#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1f#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256HeadRegs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256Head`
(function offsets 0x2c to 0x2cc of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256Head T.init).getD T.init

end AesGcmPlain.D256HeadSeg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256L1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256L1`, function
offsets 0x354 to 0x558 of `aes_gcm_dec_256_kernel` (text offset 29828). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256L1 : List (BitVec 32) := [1309162581#32, 1846231403#32, 1847794915#32, 1311263296#32, 1311270912#32, 1310211158#32, 1311263297#32, 1311270945#32, 2657550658#32, 2662269218#32, 1848319108#32, 1522534793#32, 1311263328#32, 1311270912#32, 1310211192#32, 1311263329#32, 1311270945#32, 1309162615#32, 1324343433#32, 1578632328#32, 2657550659#32, 1311263360#32, 1311270912#32, 2852749673#32, 1311263298#32, 1311270978#32, 2662269219#32, 1311263361#32, 1311270945#32, 774118664#32, 1311263392#32, 1311270912#32, 3389915862#32, 1311263330#32, 1311270978#32, 1578632746#32, 1311263393#32, 1311270945#32, 1310722246#32, 1311263299#32, 1311271011#32, 3389850293#32, 1311263362#32, 1311270978#32, 2827049045#32, 250601611#32, 1324277924#32, 1311263394#32, 1311270978#32, 1310722279#32, 250274058#32, 3389850359#32, 250536104#32, 3389915928#32, 1847860521#32, 1311263426#32, 1311270978#32, 1311263331#32, 1311271011#32, 1578632356#32, 1311263424#32, 1311270912#32, 1848122731#32, 1311263458#32, 1311270978#32, 285214092#32, 1311263363#32, 1311271011#32, 1578632392#32, 1311263425#32, 1311270945#32, 774184068#32, 250470597#32, 1311263395#32, 1311271011#32, 774249736#32, 1311263457#32, 1311270945#32, 1311263456#32, 1311270912#32, 1847926123#32, 250732676#32, 1522534793#32, 1311263489#32, 1311270945#32, 1847067912#32, 1311263488#32, 1311270912#32, 285214092#32, 1311263427#32, 1311271011#32, 1311263521#32, 1311270945#32, 1847860554#32, 1311263520#32, 1311270912#32, 1324212420#32, 1578632422#32, 1311263459#32, 1311271011#32, 1324409096#32, 1311263552#32, 1311270912#32, 1847860521#32, 1311263491#32, 1311271011#32, 250405092#32, 2852749673#32, 1848122698#32, 1324146917#32, 1311263584#32, 1311270912#32, 774315206#32, 1311263553#32, 1311270945#32, 1311263490#32, 1311270978#32, 1847926057#32, 1311263616#32, 1311270912#32, 250667206#32, 252109896#32, 1311263522#32, 1311270978#32, 1847860587#32, 1311263648#32, 1311270912#32, 1311263523#32, 1311271011#32]
def iD256L1 : List Instr :=
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x15#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x07#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x03#5 0x17#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x05#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x08#5 0x0a#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x05#5 0x08#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x05#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x06#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x06#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x06#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x04#5 0x04#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x06#5 0x04#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x07#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x07#5 0x04#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x07#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x07#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x06#5 0x06#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256L1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256L1`
(function offsets 0x354 to 0x558 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256L1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256L1 T.init).getD T.init

end AesGcmPlain.D256L1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256L2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256L2`, function
offsets 0x55c to 0x68c of `aes_gcm_dec_256_kernel` (text offset 30348). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256L2 : List (BitVec 32) := [1311263554#32, 1311270978#32, 1847991626#32, 1311263680#32, 1311270912#32, 250143015#32, 1848188262#32, 1311263585#32, 1311270945#32, 1289711620#32, 1311263712#32, 1846100265#32, 1311263617#32, 1311270945#32, 1847991626#32, 1311263586#32, 1311270978#32, 1289711621#32, 1311263555#32, 1311271011#32, 1847598208#32, 1311263649#32, 1311270945#32, 2827051095#32, 1311263618#32, 1311270978#32, 1848057162#32, 1311263587#32, 1311271011#32, 1289711622#32, 1311263681#32, 1311270945#32, 1289711623#32, 1311263650#32, 1311270978#32, 1310211079#32, 1311263619#32, 1311271011#32, 1848188234#32, 1311263713#32, 1309162502#32, 1311263682#32, 1311270978#32, 2657550656#32, 1311263651#32, 1311271011#32, 2662269216#32, 250143048#32, 1847663777#32, 1522534793#32, 1311263714#32, 2852749673#32, 3942973471#32, 285214092#32, 3389849798#32, 3389915367#32, 1310211124#32, 1847729346#32, 1848122731#32, 1311263683#32, 1311271011#32, 1309162547#32, 2657550657#32, 1846165834#32, 2662269217#32, 1522534793#32, 285214092#32, 1311263715#32, 2852749673#32, 1310722213#32, 3389915796#32, 2827033670#32, 3389850227#32, 2827046995#32, 1310722180#32, 1848253803#32]
def iD256L2 : List Instr :=
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x07#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1f#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x04#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1f#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x00#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x01#5 0x03#5 0x05#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1f#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x01#5 0x14#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x06#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x01#5 0x13#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x01#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x01#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1f#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x05#5 0x05#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x07#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256L2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256L2`
(function offsets 0x55c to 0x68c of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256L2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256L2 T.init).getD T.init

end AesGcmPlain.D256L2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256LB1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256LB1`, function
offsets 0x690 to 0x868 of `aes_gcm_dec_256_kernel` (text offset 30656). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256LB1 : List (BitVec 32) := [1846231403#32, 1309162581#32, 1847794915#32, 1311263296#32, 1311270912#32, 1310211158#32, 1311263297#32, 1311270945#32, 2657550658#32, 2662269218#32, 1522534793#32, 1848319108#32, 1310722246#32, 2852749673#32, 1309162615#32, 1311263329#32, 1311270945#32, 1310211192#32, 250601611#32, 1578632328#32, 2657550659#32, 1324343433#32, 2662269219#32, 1311263298#32, 1311270978#32, 1578632746#32, 1311263328#32, 1311270912#32, 774118664#32, 1324277924#32, 1311263330#32, 1311270978#32, 1310722279#32, 1311263299#32, 1311271011#32, 250274058#32, 1847860521#32, 250536104#32, 1311263331#32, 1311271011#32, 1578632356#32, 1311263360#32, 1311270912#32, 1311263361#32, 1311270945#32, 1848122731#32, 1311263362#32, 1311270978#32, 1311263392#32, 1311270912#32, 1578632392#32, 1311263363#32, 1311271011#32, 774184068#32, 250470597#32, 1311263424#32, 1311270912#32, 1311263395#32, 1311271011#32, 774249736#32, 250732676#32, 1311263456#32, 1311270912#32, 1847926123#32, 1311263427#32, 1311271011#32, 1324146917#32, 1847860554#32, 1324212420#32, 1311263459#32, 1311271011#32, 1847067912#32, 1311263394#32, 1311270978#32, 1311263393#32, 1311270945#32, 1847860521#32, 250405092#32, 1311263426#32, 1311270978#32, 1578632422#32, 1311263425#32, 1311270945#32, 1324409096#32, 1311263458#32, 1311270978#32, 774315206#32, 1311263457#32, 1311270945#32, 1311263491#32, 1311271011#32, 1848122698#32, 1311263490#32, 1311270978#32, 1311263488#32, 1311270912#32, 252109896#32, 1311263489#32, 1311270945#32, 1847860587#32, 250667206#32, 1311263523#32, 1311271011#32, 1847926057#32, 1311263521#32, 1311270945#32, 1311263520#32, 1311270912#32, 1847991626#32, 1311263555#32, 1311271011#32, 1311263522#32, 1311270978#32, 1848188262#32, 1311263553#32, 1311270945#32, 1311263552#32, 1311270912#32]
def iD256LB1 : List Instr :=
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x02#5 0x15#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x07#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x02#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x02#5) ::
  (Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0b#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x06#5 0x06#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x03#5 0x18#5) ::
  (Arm64.Instr.simdPmull false true 0x0f#5 0x04#5 0x0b#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x04#5 0x08#5) ::
  (Arm64.Instr.fmovGprVec true 0x1#2 0x0#2 0x7#3 0x0a#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x0f#5 0x04#5 0x09#5) ::
  (Arm64.Instr.fmovGprVec true 0x2#2 0x1#2 0x7#3 0x09#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x11#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x04#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull true true 0x0e#5 0x05#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x07#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x12#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull false true 0x0a#5 0x08#5 0x0a#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x0e#5 0x05#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x13#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x05#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x06#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x14#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x05#5 0x03#5 0x04#5 0x04#5) ::
  (Arm64.Instr.simdPmull false true 0x0d#5 0x06#5 0x05#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x06#5 0x03#5 0x08#5 0x08#5) ::
  (Arm64.Instr.simdPmull false true 0x11#5 0x04#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdPmull true true 0x0c#5 0x07#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull true true 0x0d#5 0x06#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x15#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.simdPmull false true 0x0c#5 0x07#5 0x04#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdDupScalar 0x18#5 0x07#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x16#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdPmull true true 0x10#5 0x08#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame false true 0x0#2 0x07#5 0x03#5 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x17#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x6#3 0x1c#5 0x02#5 0x08#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x18#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x04#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.simdPmull false true 0x10#5 0x06#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x05#5 0x03#5 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x19#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0b#5 0x06#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256LB1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256LB1`
(function offsets 0x690 to 0x868 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256LB1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256LB1 T.init).getD T.init

end AesGcmPlain.D256LB1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256LB2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256LB2`, function
offsets 0x86c to 0x944 of `aes_gcm_dec_256_kernel` (text offset 31132). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256LB2 : List (BitVec 32) := [1311263554#32, 1311270978#32, 1311263585#32, 1311270945#32, 1847991626#32, 250143015#32, 1311263586#32, 1311270978#32, 1846100265#32, 1311263587#32, 1311271011#32, 1311263584#32, 1311270912#32, 1848057162#32, 1311263618#32, 1311270978#32, 1311263619#32, 1311271011#32, 1311263616#32, 1311270912#32, 3389915862#32, 1311263617#32, 1311270945#32, 3389850359#32, 1311263650#32, 1311270978#32, 1848188234#32, 1311263648#32, 1311270912#32, 285214092#32, 1311263649#32, 1311270945#32, 3389850293#32, 1311263682#32, 1311270978#32, 250143048#32, 3389915928#32, 1311263651#32, 1311271011#32, 2827049045#32, 1311263681#32, 1311270945#32, 1846165834#32, 1311263680#32, 1311270912#32, 2827051095#32, 1311263683#32, 1311271011#32, 1848122731#32, 1311263713#32, 1311263712#32, 1311263715#32, 1311263714#32, 1848253803#32]
def iD256LB2 : List Instr :=
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x06#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x09#5 0x07#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdExt true 0x09#5 0x8#4 0x09#5 0x09#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x07#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x09#5 0x03#5 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) ::
  (Arm64.Instr.simdPmull false true 0x08#5 0x0a#5 0x08#5) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1d#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) ::
  (Arm64.Instr.simdExt true 0x0a#5 0x8#4 0x0a#5 0x0a#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) ::
  (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64)) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1e#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x08#5 0x03#5 0x0b#5 0x0b#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1f#5) ::
  (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1f#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x0a#5 0x03#5 0x0b#5 0x0b#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256LB2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256LB2`
(function offsets 0x86c to 0x944 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256LB2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256LB2 T.init).getD T.init

end AesGcmPlain.D256LB2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T0Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256T0`, function
offsets 0x944 to 0x968 of `aes_gcm_dec_256_kernel` (text offset 31348). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256T0 : List (BitVec 32) := [3405774981#32, 1289711621#32, 1847598240#32, 1309162502#32, 1310211079#32, 1846231400#32, 4043358399#32, 3389849798#32, 3389915367#32]
def iD256T0 : List Instr :=
  (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x00#5) true 0x1f#5 0x05#5) ::
  (Arm64.Instr.simdThreeSame true true 0x0#2 0x00#5 0x03#5 0x05#5 0x00#5) ::
  (Arm64.Instr.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x06#5) ::
  (Arm64.Instr.simdInsDup true false 0x18#5 0x7#4 0x00#5 0x07#5) ::
  (Arm64.Instr.simdExt true 0x0b#5 0x8#4 0x0b#5 0x08#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x030#12 false) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) ::
  (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T0Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256T0`
(function offsets 0x944 to 0x968 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256T0Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256T0 T.init).getD T.init

end AesGcmPlain.D256T0Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256T1`, function
offsets 0x96c to 0x988 of `aes_gcm_dec_256_kernel` (text offset 31388). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256T1 : List (BitVec 32) := [1358955916#32, 1319246915#32, 251716618#32, 251716619#32, 4043342015#32, 251716617#32, 1319181346#32]
def iD256T1 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x02#5 0x03#5 0x02#5 0x03#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x0a#5) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x0b#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x020#12 false) ::
  (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x09#5) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x02#5) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256T1`
(function offsets 0x96c to 0x988 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256T1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256T1 T.init).getD T.init

end AesGcmPlain.D256T1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256T2`, function
offsets 0x98c to 0x998 of `aes_gcm_dec_256_kernel` (text offset 31420). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256T2 : List (BitVec 32) := [1358955916#32, 1319181347#32, 4043325631#32]
def iD256T2 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) ::
  (Arm64.Instr.simdThreeSame true false 0x2#2 0x01#5 0x03#5 0x01#5 0x03#5) ::
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x010#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256T2`
(function offsets 0x98c to 0x998 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256T2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256T2 T.init).getD T.init

end AesGcmPlain.D256T2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T3Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `D256T3`, function
offsets 0x99c to 0x9a0 of `aes_gcm_dec_256_kernel` (text offset 31436). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

def wD256T3 : List (BitVec 32) := [1358955916#32]
def iD256T3 : List Instr :=
  (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) 0x001#12 false) :: []

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.D256T3Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `D256T3`
(function offsets 0x99c to 0x9a0 of `aes_gcm_dec_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.D256T3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

def sym : T.SSt := (T.run iD256T3 T.init).getD T.init

end AesGcmPlain.D256T3Seg
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.HeadMath
/-! # The head of the dec-128 kernel (`+0x2c … +0x238`) in mathematical form

From the state after the prologue (`x8` the key schedule, `x16` the counter block `ivec`, `x3`
`Xi` followed by the GHASH table): the AES states of the first four counter blocks before the last
round key (`v0 … v3`), the accumulator `Xi` in GHASH order (`v11`), the hash-key registers
(`v12 … v17`), the round keys `0 … 9` (`v18 … v27`) and round key 10 in `x13`/`x14`, the counter
words (`x9`, `x12`) and the end pointers (`x4`, `x5`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- Round key `j` of the schedule at `x8`. -/
def rkm (s : State) (j : Nat) : BitVec 128 :=
  s.mem.read128 (s.regs.regs 8#5 + BitVec.ofNat 64 (16 * j))
/-- The counter block `ivec` at `x16`. -/
def civ (s : State) : BitVec 128 := s.mem.read128 (s.regs.regs 16#5)
/-- Its high word (bytes 8 … 15). -/
def hiv (s : State) : BitVec 64 := s.mem.read64 (s.regs.regs 16#5 + 8#64)
/-- The 128-bit value at `x3 + o`. -/
def tabv (s : State) (o : Nat) : BitVec 128 := s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o)

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.Step
/-! # One iteration of the dec-128 loop (`+0x2c4 … +0x57c`) in closed form

`R s pc = runI iD256L2 (shlS (runI iD256L1 s) pc)`. With `Pb s i` the input block `i` from `x0`
(read before any store of the iteration reaches it: `hd`), the iteration
* loads four input blocks, keeping the last two raw in `v6`, `v7` and the first two byte-reversed
  in `v4`, `v5` (hashed by the next iteration, `loop_ghash`);
* stores four output blocks at `x2` (`R_mem`): the two pending blocks (`v2 ⊕ K10`,
  `v7 ⊕ v3 ⊕ K10`) and the two counter blocks `v0`, `v1` finished on `P 0`, `P 1`;
* starts the counter blocks of the next iteration. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The state after one iteration (before the back branch). -/
def R (s : State) (pc : BitVec 64) : State := runI iD256L2 (shlS (runI iD256L1 s) pc)

/-- The counter block a pair `hi : lo` of general registers makes. -/
def cblk (h l : BitVec 64) : BitVec 128 := h ++ (l.zeroExtend 128).truncate 64

/-- Input block `i` from `x0`. -/
abbrev Pb (s : State) (i : Nat) : BitVec 128 := pin s i

/-- The reads of the iteration see the memory before its stores. -/
abbrev Hd (s : State) : Prop :=
  ∀ t, t < 64 → ∀ u, u < 32 → s.regs.regs 0#5 + BitVec.ofNat 64 t ≠ s.regs.regs 2#5 + BitVec.ofNat 64 u

section
variable (s : State) (pc : BitVec 64)

/-- The general registers the loop keeps. -/
def keptR : List Nat := [1, 3, 4, 5, 8, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31]

end

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.LBMath
/-! # The last batch of the dec-128 kernel (`+0x580 … +0x7b4`, `shl` at `+0x6b0`) in closed form

`RL s pc = runI iD256LB2 (shlS (runI iD256LB1 s) pc)`: the two pending blocks are stored
(`v2 ⊕ K10`, `v7 ⊕ v3 ⊕ K10`), the four held ciphertext blocks hashed into `v11`, and the AES states
of the counter blocks in `v0`, `v1`, `x9`, and `x12` computed before the last round key. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The state after the last batch. -/
def RL (s : State) (pc : BitVec 64) : State := runI iD256LB2 (shlS (runI iD256LB1 s) pc)

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.Loop
/-! # The main loop of the dec-128 kernel (`+0x2c4 … +0x57c`, back branch `b.lt` at `+0x57c`)

`At pl ex g m0 off k s`: at text offset `off` (29828 = `+0x2c4`, or 30656 = `+0x580` after the loop), with `k`
input blocks loaded, `k - 2` output blocks written, the ciphertext blocks `k-4 … k-1` held for
hashing (`v4`, `v5` byte-reversed, `v6`, `v7` raw), blocks `k-2`, `k-1` decrypted up to the last
round key (`v2`, `v3`), the counter blocks of `k`, `k+1` in `v0`, `v1` and of `k+2`, `k+3` in
`x9`/`x12`, and `v11` the GHASH of the first `k - 4` blocks. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- Round key `j` in the memory before the run. -/
def Kv (g : LG) (m0 : Memory) (j : Nat) : BitVec 128 := m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j))
/-- Input block `j`. -/
def xb (g : LG) (j : Nat) : List (BitVec 8) := (g.x.drop (16 * j)).take 16
/-- Number of four-block batches before the tail. -/
def B4 (g : LG) : Nat := (g.N - 1) / 4

structure At (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (off k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 off
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (k - 2))
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g)
  r10 : g.r0 10#5 = lo g.c0
  r11 : g.r0 11#5 = zw (hi g.c0)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 14
  x9 : s.regs.regs 9#5 = zw (hi g.c0) ||| (revW (cnt (hi g.c0) (k + 2)) <<< 32)
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 3)
  v0 : s.vregs.regs 0#5 = ctrW g.c0 k
  v1 : s.vregs.regs 1#5 = ctrW g.c0 (k + 1)
  v2 : s.vregs.regs 2#5 = s.vregs.regs 6#5 ^^^ aesPre 14 (Kv g m0) (ctrW g.c0 (k - 2))
  v3 : s.vregs.regs 3#5 = aesPre 14 (Kv g m0) (ctrW g.c0 (k - 1))
  c4 : leBytes 16 (AesGcmAllFw.rev64 (s.vregs.regs 4#5)) = xb g (k - 4)
  c5 : leBytes 16 (AesGcmAllFw.rev64 (s.vregs.regs 5#5)) = xb g (k - 3)
  c6 : leBytes 16 (s.vregs.regs 6#5) = xb g (k - 2)
  c7 : leBytes 16 (s.vregs.regs 7#5) = xb g (k - 1)
  v11 : s.vregs.regs 11#5 = g.acc false (k - 4)
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 14 → rkv s j = Kv g m0 j
  ge4 : 4 ≤ k
  le : k ≤ 4 * B4 g
  mem : MemAt g m0 s.mem (k - 2)

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The block values the iteration stores. -/
def stv (s : State) : Nat → BitVec 128
  | 0 => s.vregs.regs 2#5 ^^^ kx s
  | 1 => s.vregs.regs 7#5 ^^^ s.vregs.regs 3#5 ^^^ kx s
  | 2 => Pb s 0 ^^^ aesPre 14 (rkv s) (s.vregs.regs 0#5) ^^^ kx s
  | _ => Pb s 1 ^^^ aesPre 14 (rkv s) (s.vregs.regs 1#5) ^^^ kx s

end

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.Mid
/-! # The dec-128 kernel from the head's branch (`+0x23c`) to the loop or the last batch

`HdOut`: the state at the head's branch, the AES states of counter blocks `0 … 3` (before the last
round key) in `v0 … v3`, nothing written. `fb_step`: the first batch (`+0x240 … +0x2c0`) when
`B4 ≥ 1`: it loads blocks `0 … 3`, writes blocks `0`, `1` and leaves `At … 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

structure HdOut (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 29692
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp
  x2 : s.regs.regs 2#5 = g.out
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r5 : g.r0 5#5 = g.inp + BitVec.ofNat 64 (64 * B4 g)
  r10 : g.r0 10#5 = lo g.c0
  r11 : g.r0 11#5 = zw (hi g.c0)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 14
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) 4
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 14 → rkv s j = Kv g m0 j
  aes : ∀ j, j < 4 → s.vregs.regs (BitVec.ofNat 5 j) = aesPre 14 (Kv g m0) (ctrW g.c0 j)
  v11 : s.vregs.regs 11#5 = g.acc false 0
  flags : s.pstate = (AddWithCarry64 g.inp (~~~(g.inp + BitVec.ofNat 64 (64 * B4 g))) true).2
  N1 : 1 ≤ g.N
  mem : MemAt g m0 s.mem 0

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.LB
/-! # The last batch of the dec-128 kernel: from `+0x580` to the tail `+0x7b4`

`TailIn k`: at the tail (text 31348), `k` blocks written and hashed, the AES states of the counter
blocks `k … k+3` (before the last round key) in `v0 … v3`. Reached from the last batch
(`k = 4 B4 ≥ 4`) or straight from the head's branch (`B4 = 0`, `k = 0`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

structure TailIn (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 31348
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k)
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k)
  xk : ∀ r ∈ keptR, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 14
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) (k + 4)
  hregs : HRegs g.H s.vregs.regs
  rk : ∀ j, j < 14 → rkv s j = Kv g m0 j
  aes : ∀ j, j < 4 → s.vregs.regs (BitVec.ofNat 5 j) = aesPre 14 (Kv g m0) (ctrW g.c0 (k + j))
  v11 : s.vregs.regs 11#5 = g.acc false k
  kN : k < g.N
  Nk : g.N ≤ k + 4
  mem : MemAt g m0 s.mem k

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailAcc
/-! # The GHASH accumulators of the dec-128 tail (`+0x814 … +0x8e8`)

The tail hashes its `r ≤ 4` blocks with the powers `H^r … H^1`; after some of them, with `m` still to
come, the three Karatsuba sums are `accLp H m cs`, `accHp H m cs`, `accMp H m cs` (as `accL` etc.,
each power raised by `m`). Each of `C3`, `C2`, `C1` adds one block, with the power `4`, `3`, `2`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The twisted power `H^p`. -/
def tw (H : BitVec 128) (p : Nat) : BitVec 128 := twist (hpow H p)

def accLp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c) (lo (tw H (cs.length + 1 + m))) ^^^ accLp H m cs
def accHp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (hi c) (hi (tw H (cs.length + 1 + m))) ^^^ accHp H m cs
def accMp (H : BitVec 128) (m : Nat) : List (BitVec 128) → BitVec 128
  | [] => 0
  | c :: cs => pm (lo c ^^^ hi c) (lo (tw H (cs.length + 1 + m)) ^^^ hi (tw H (cs.length + 1 + m))) ^^^
      accMp H m cs

/-- The blocks hashed, the first one XORed with the accumulator `Y`. -/
def xorHead (Y : BitVec 128) : List (BitVec 128) → List (BitVec 128)
  | [] => []
  | b :: bs => (Y ^^^ b) :: bs

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.Tail
/-! # The tail of the dec-128 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
31444, 31508, 31580, 31656): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- What the entry registers `g.r0` hold (those the tail reads). -/
structure REnvD (g : LG) : Prop where
  r1 : g.r0 1#5 = BitVec.ofNat 64 (128 * g.N)
  r3 : g.r0 3#5 = g.xiP
  r4 : g.r0 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
  r15 : g.r0 15#5 = BitVec.ofNat 64 (16 * g.N)
  r16 : g.r0 16#5 = g.ivP

/-- The general registers the tail keeps until `F1` (`keptR` without `x5`). -/
def keptT : List Nat := [1, 3, 4, 8, 10, 11, 13, 14, 15, 16, 17, 18, 25, 26, 27, 28, 29, 30, 31]

/-- Ciphertext block `i` as a GHASH block. -/
def cb (g : LG) (i : Nat) : BitVec 128 := blockOfBytes (xb g i)

/-- The tail blocks `k … j-1`, the first XORed with the accumulator. -/
def hl (g : LG) (k j : Nat) : List (BitVec 128) :=
  xorHead (g.acc false k) ((List.range (j - k)).map fun i => cb g (k + i))

/-- Text offset of the tail segment with `m` blocks to go. -/
def tcPc : Nat → Nat
  | 4 => 31444
  | 3 => 31508
  | 2 => 31580
  | _ => 31656

structure TC (pl : Placement) (ex : String → Option (State → State)) (g : LG) (m0 : Memory)
    (k m : Nat) (s : State) : Prop where
  pc : s.pc = pl.base + BitVec.ofNat 64 (tcPc m)
  run : s.status = .Running
  code : (P pl ex).CodeLoaded s.mem
  al : s.spAligned = true
  sp : s.sp = g.sp0
  x0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (g.N - m + 1))
  x2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * (g.N - m))
  xk : ∀ r ∈ keptT, s.regs.regs (BitVec.ofNat 5 r) = g.r0 (BitVec.ofNat 5 r)
  r1314 : g.r0 14#5 ++ g.r0 13#5 = Kv g m0 14
  x12 : s.regs.regs 12#5 = cnt (hi g.c0) g.N
  h : HRegs g.H s.vregs.regs
  ct : leBytes 16 (s.vregs.regs 5#5) = xb g (g.N - m)
  pt : leBytes 16 (s.regs.regs 7#5 ++ s.regs.regs 6#5) = (g.y.drop (16 * (g.N - m))).take 16
  aes : ∀ i, 1 ≤ i → i < m →
    s.vregs.regs (BitVec.ofNat 5 (4 - m + i)) = aesPre 14 (Kv g m0) (ctrW g.c0 (g.N - m + i))
  v8 : s.vregs.regs 8#5 = swap64 (if g.N - m = k then g.acc false k else 0)
  acc : m ≠ 4 → s.vregs.regs 9#5 = accLp g.H m (hl g k (g.N - m)) ∧
    s.vregs.regs 10#5 = accMp g.H m (hl g k (g.N - m)) ∧
    s.vregs.regs 11#5 = accHp g.H m (hl g k (g.N - m))
  kN : k < g.N
  Nk : g.N ≤ k + 4
  m1 : 1 ≤ m
  km : k + m ≤ g.N
  mem : MemAt g m0 s.mem (g.N - m)

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.D256.TailFin
/-! # The last block of the dec-128 tail (`F1`, `shl`, `F2`) in closed form

With `x1 = 128 N` the masks are all ones: `F1` leaves `v5`, `x6`, `x7` as they are and the
merge words `x4`, `x5` (read from the output block) are zero, so `F2` stores the pending
plaintext `x7:x6`. `F2` writes the counter word, the output block and `Xi` in this order; the
first two commute (`w128_w32_comm`), giving the order of `end_mem`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D256

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

/-! ## Masks -/

/-- The shift amount of the mask, `(128 - len mod 128) mod 128`. -/
def mAmt (x : BitVec 64) : BitVec 64 :=
  ((0#64) - ((x &&& (0x000000000000007f#64)) - ((0x080#12).zeroExtend 64))) &&& (0x000000000000007f#64)

/-! ## Memory: the counter word and the output block commute -/

/-! ## `F1` and `F2` -/

end AesGcmPlain.D256
end

section
-- module Solutions.AesGcmDebianAllPlainD.PGlueBack
/-! # The footprint comes back (port of `AesGcmDebianCtKenc/Frame.lean`, `Back.lean`)

`Dlt W m₀ m`: `m` has the permissions and anonymous bits of `m₀`, sets no new lazy-free byte, and
has the same bytes outside `W`. A run that changes only bytes of owned regions leaves a memory
satisfying the same separating conjunction with new contents of those regions (`back1`, `back4`).
Also: distinct pieces of a separating conjunction do not overlap (`disj_*`), and owned bytes that
are `Readable` as `y` hold `y` (`bytes_eq_of_readable`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw

/-- `a` is one of the `n` bytes at `b`. -/
def InR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Prop := ∃ i, i < n ∧ a = b + BitVec.ofNat 64 i

structure Dlt (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  lazy : ∀ a, m.isLazyFree a = true → m0.isLazyFree a = true
  out : ∀ a, ¬ W a → m.read8 a = m0.read8 a ∧ m.isLazyFree a = m0.isLazyFree a

/-- Copy the `n` bytes at `a` of `src` into `m`. -/
def copy (src m : Memory) (a : BitVec 64) : Nat → Memory
  | 0 => m
  | n + 1 => (copy src m a n).write8 (a + BitVec.ofNat 64 n) (src.read8 (a + BitVec.ofNat 64 n))

/-! ## Disjointness of the pieces -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PGluePre
/-! # The memory of the contract in a normal form

`Shape`: the four owned regions the kernel writes (output buffer, `Xi`, `ivec`, the 112-byte stack
frame) first, then the separate input (if any), the table, the key schedule and the frame `F`.
`pre_shape` brings `bulkMem ∗ stackFrame ∗ F` into it, `post_of_shape` takes it back to the
postcondition's form. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- The input when it is a separate buffer. -/
def inPart : Option Bool → BitVec 64 → List (BitVec 8) → SepProp
  | none, _, _ => emp
  | some ro, inp, x => bytesIn ro inp x

def Shape (io : Option Bool) (inp out xiP ivP keyP fr : BitVec 64) (roH roK : Bool)
    (x ks buf xi ivb st : List (BitVec 8)) (H : BitVec 128) (F : SepProp) : SepProp :=
  (out ↦ₛ buf) ∗ (xiP ↦ₛ xi) ∗ (ivP ↦ₛ ivb) ∗ (fr ↦ₛ st) ∗ inPart io inp x ∗
    bytesIn roH (xiP + 32#64) (htable H) ∗ bytesIn roK keyP ks ∗ F

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.EGlue
/-! # From the contract's memory to `Layout`, and back (shared by the plain kernels)

`gfacts_of`: `Layout` and the frame's disjointness from a memory in `Shape`. `dlt_pro`, `dlt_end`:
the bytes the prologue and the rest of the run change. `shape_pro`, `shape_end`: the memory stays
in `Shape`, at the end with the output, `Xi` and `ivec` read off. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-- The facts the run needs of the memory `m0` after the prologue (frame at `fr`). -/
structure GFacts (g : LG) (m0 : Memory) (fr : BitVec 64) : Prop where
  L : Layout g m0
  houtR : Rd m0 g.out (16 * g.N)
  frO : ∀ i j, i < 112 → j < 16 * g.N → fr + BitVec.ofNat 64 i ≠ g.out + BitVec.ofNat 64 j
  frX : ∀ i j, i < 112 → j < 16 → fr + BitVec.ofNat 64 i ≠ g.xiP + BitVec.ofNat 64 j
  frI : ∀ i j, i < 112 → j < 16 → fr + BitVec.ofNat 64 i ≠ g.ivP + BitVec.ofNat 64 j

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.EGlueMain
/-! # The contract of a plain kernel on a nonempty input, from its core (shared by the kernels)

`main_nonempty`: `bti; cbz`, the prologue, the kernel's core (from `+0x2c` to the epilogue, a
hypothesis `core` proved per kernel), the epilogue and `ret`. `epi_done`: the epilogue restores
`x19 … x24` and `d8 … d15` from the frame the prologue wrote, and the run kept `x25 … x30`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D

section
variable {pl : Placement} {ex : String → Option (State → State)}

/-- The core of a plain kernel at text offset `K` with its epilogue at `E`: from after the prologue
to the epilogue. -/
def CoreOk (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (K E kl : Nat)
    (enc : Bool) : Prop :=
  ∀ (g : LG) (t : State), Layout g t.mem → g.key.length = kl → 1 ≤ g.N →
    Rd t.mem g.out (16 * g.N) → t.pc = pl.base + BitVec.ofNat 64 (K + 44) →
    t.status = .Running → (P pl ex).CodeLoaded t.mem → t.spAligned = true → t.sp = g.sp0 →
    t.regs.regs 0#5 = g.inp → t.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N) →
    t.regs.regs 2#5 = g.out → t.regs.regs 3#5 = g.xiP → t.regs.regs 8#5 = g.keyP →
    t.regs.regs 16#5 = g.ivP → Reach cpu (P pl ex) t (AtEnd pl ex g t.mem E enc t.regs.regs)

end

end AesGcmPlain
end


